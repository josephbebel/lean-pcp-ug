import PCP.BGHSV04.Transform.WalkHitterCard
import Probability.Average.Lemmas

/-!
# An exponential tail for the expander walk, and the robustness it preserves

Part of the proof of Theorem 2.6 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Short PCPs
Verifiable in Polylogarithmic Time*. This file supplies the probabilistic ingredient of the
robustness clause of `PCP.BGHSV05.exists_terminalSamplerRepeat`, an exponential lower tail for the
average of an indicator along an expander walk, and uses it to show that robustness survives
repetition along the walk.

## The walk machinery used

The module `PCP.Repetition.ExpanderWalkHitter` contains a `t`-step walk on a spectrally certified
regular graph: `PCP.PoweredSample`, `PCP.poweredQueries`, the normalized transition operator
`PCP.Dinur.ConstraintGraph.normalizedAdj` with its decay on the orthogonal complement of the
all-ones vector, the restricted-operator norm bound `PCP.restrictedOperator_norm_le`
(`‖P_A M^r P_A‖ ≤ Pr[A] + (λ/D)^r`), the geometric hitting bound
`PCP.expanderWalk_restrictedHit_le`, and constant-degree expanders
(`PCP.BGHSV04.exists_uniformSignedSpectralWitness`, via the Reingold–Vadhan–Wigderson zig-zag
product).

The available deviation bound for the *average* along the walk,
`PCP.BGHSV04.goldreich_poweredWalk_deviation_eventProb_le`,

  `Pr[γ ≤ |avgⱼ f(walkⱼ) − 𝔼f|] ≤ (1 + 2α/(1−α)) / (t·γ²)`,  `α = (λ/D)^r`,

is a **second-moment (Chebyshev)** estimate obtained from `PCP.poweredQueries_covariance_abs_le`,
and forces `t = Θ(1/(ε γ²))`. `poweredWalk_indicatorLowerTail_le` below is the exponential
counterpart.

## The method: a diagonal reweighting

Gillman's Chernoff bound for expander walks uses an eigenvalue perturbation estimate for
`M^r·diag(exp(s·f))`. That is not needed here: the tail is only applied to an indicator, and for a
`{0,1}`-valued `f` the weight `g = 2 − f` takes only the values `1` and `2`, so

  `∏ⱼ g(walkⱼ) = 2^(#{j : f(walkⱼ) = 0})`,

and the tail is Markov's inequality applied to that product. Its expectation is controlled by
`walkWeightVec`, the analogue of `PCP.qvec` with the projection `diag (1_A)` replaced by `diag g`
(`walkWeightVec_eq_prodWalk`), whose norm decays at the rate `√(𝔼[g²]) + max|g|·(λ/D)^r` by the
same top-eigenvector split that proves `PCP.restrictedOperator_norm_le`
(`norm_weightVec_normalizedAdj_pow_le`). At `𝔼f ≥ 1/2` and `(λ/D)^r ≤ 1/100` the rate is at most
`81/50`, whereas the event costs `2^(7t/8)`, and

  `(81/50)^8 ≤ 64 = 2^7 / 2`

says that every eight walk steps gain a factor two (`betaPow_div_two_pow_le`). Hence
`Pr[avgⱼ f(walkⱼ) ≤ 1/8] ≤ (8/5)·(1/2)^(t/8)`.

## Why the tail is applied to an indicator, not to the local distance

Applying an additive deviation bound directly to the local-distance function `D` with `γ = ρ/2`
would need `t = Θ(log(1/ε)/ρ²)`, and the terminal query count
`PCP.BGHSV05.terminalQueryCount cQ δ γ = cQ·⌈1/δ⌉·(⌈log₂(1/γ)⌉+1)` has no room for a `1/ρ²`.

Instead, `PCP.BGHSV05.RobustVerifierSpec` records
`PCP.BGHSV04.PCPPVerifier.RobustSoundnessProb ρ s`, the *probabilistic* robustness of
Definition 2.6, and not the weaker expected-distance `PCP.BGHSV04.PCPPVerifier.RobustSoundness`. At
soundness error `1/2` it says the **bad** randomness set `{R | D R ≤ ρ}` has measure at most `1/2`,
so the indicator of the *good* set has mean at least `1/2`, and the tail threshold can be the
constant fraction `1/8`. Then `t = Θ(log(1/ε))` with no `ρ` anywhere, which is
`t ≤ cT · PCP.BGHSV05.terminalSoundnessFactor ε`, and the surviving robustness is `ρ/8`.

`hitterRepeat_robustSoundnessProb_of_quarter_deviation` is that step. Its hypothesis `havg` is
stated for `{0,1}`-valued `f` of mean at least `1/2`; the function it is applied to is an
indicator, so this restriction costs nothing.
-/

namespace PCP.BGHSV05
section

noncomputable section

open scoped BigOperators

/-! ## The diagonal reweighting of the powered walk operator

For `f` an **indicator**, the whole tail follows from the operator estimate behind
`PCP.restrictVec` in `PCP.Repetition.ExpanderWalkHitter`, applied to the diagonal operator
`diag g` with the two-valued weight `g = 2 - f` in place of the projection `diag (1_A)`. The
argument does not use that `g` takes two values, so it is set up for a general bounded weight `g`
and specialized at the end.

`PCP.restrictVec A x` is `weightVec (indicator A) x`, so `walkWeightVec` below is the analogue of
`PCP.qvec`, with the conjunction "the walk stays in `A`" replaced by the product of the weights
along the walk. -/

section WalkWeights

open PCP PCP.Dinur.ConstraintGraph
open scoped RealInnerProductSpace

variable {V : Type}

/-- Coordinatewise multiplication by a weight `g` — the diagonal operator `diag g`.
`PCP.restrictVec A` is the special case `g = 1_A`. -/
noncomputable def weightVec (g : V → ℝ) (x : EuclideanSpace ℝ V) : EuclideanSpace ℝ V :=
  (WithLp.equiv 2 (V → ℝ)).symm (fun v => g v * x v)

theorem weightVec_apply (g : V → ℝ) (x : EuclideanSpace ℝ V) (v : V) :
    weightVec g x v = g v * x v := rfl

theorem weightVec_add (g : V → ℝ) (x y : EuclideanSpace ℝ V) :
    weightVec g (x + y) = weightVec g x + weightVec g y := by
  ext v
  simp [weightVec_apply, mul_add]

theorem weightVec_smul (g : V → ℝ) (c : ℝ) (x : EuclideanSpace ℝ V) :
    weightVec g (c • x) = c • weightVec g x := by
  ext v
  simp only [weightVec_apply, PiLp.smul_apply, smul_eq_mul]
  ring

variable [Fintype V]

/-- The squared Euclidean norm as a plain coordinate sum. -/
theorem euclideanNorm_sq (x : EuclideanSpace ℝ V) : ‖x‖ ^ 2 = ∑ v : V, (x v) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  exact Finset.sum_congr rfl (fun v _ => by rw [Real.norm_eq_abs, sq_abs])

/-- Comparison of nonnegative reals through their squares. -/
theorem le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith [hb, h]

/-- `diag g` has operator norm at most any pointwise bound on `|g|`. -/
theorem norm_weightVec_le {g : V → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ v, |g v| ≤ c)
    (x : EuclideanSpace ℝ V) : ‖weightVec g x‖ ≤ c * ‖x‖ := by
  refine le_of_sq_le_sq_nonneg (by positivity) ?_
  rw [mul_pow, euclideanNorm_sq, euclideanNorm_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hgv : (g v) ^ 2 ≤ c ^ 2 := by
    have h1 := hg v
    have h2 : (g v) ^ 2 = |g v| ^ 2 := (sq_abs _).symm
    nlinarith [abs_nonneg (g v)]
  rw [weightVec_apply, mul_pow]
  nlinarith [sq_nonneg (x v)]

variable [DecidableEq V]

/-- **The weighted walk vector.** `walkWeightVec G D r g k = (diag g ∘ M^r)^k (diag g 𝟙)`, the
exact analogue of `PCP.qvec` with the indicator of the base event replaced by the weight `g`.
-/
noncomputable def walkWeightVec {S : Type} (G : PCP.Dinur.ConstraintGraph V S) (D r : ℕ)
    (g : V → ℝ) : ℕ → EuclideanSpace ℝ V
  | 0 => weightVec g (indicatorVec (Finset.univ : Finset V))
  | (k + 1) => weightVec g (((normalizedAdj G D) ^ r) (walkWeightVec G D r g k))

/-- **The weighted analogue of `PCP.qvec_eq_avgWalk`.** `walkWeightVec … k v` times `(D^r)^k`
is the sum, over the `(D^r)^k` powered edge-choice sequences of a `k`-transition walk from `v`, of
the product of `g` along the `k + 1` visited vertices.

The proof is the same `Fin`-successor peel as `qvec_eq_avgWalk`, with `Fin.prod_univ_succ` in place
of the conjunction split. -/
theorem walkWeightVec_eq_prodWalk {S : Type} (G : PCP.Dinur.ConstraintGraph V S) {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D) (r : ℕ) (g : V → ℝ) :
    ∀ (k : ℕ) (v : V),
      walkWeightVec G D r g k v * ((D : ℝ) ^ r) ^ k =
        ∑ cs : Fin k → Fin (D ^ r),
          ∏ j : Fin (k + 1), g (walkVertex (iteratedStep (nbrStep G hreg) r) v cs j) := by
  classical
  intro k
  induction k with
  | zero =>
      intro v
      have huniq : Unique (Fin 0 → Fin (D ^ r)) := Pi.uniqueOfIsEmpty _
      rw [Fintype.sum_unique, Fin.prod_univ_one, walkVertex_zero']
      show weightVec g (indicatorVec (Finset.univ : Finset V)) v * ((D : ℝ) ^ r) ^ 0 = g v
      rw [weightVec_apply, indicatorVec_apply]
      simp
  | succ k ih =>
      intro v
      set bigstep := iteratedStep (nbrStep G hreg) r with hbigstep
      have hbridge := sum_iteratedStep_eq G hreg hDpos r v (walkWeightVec G D r g k)
      rw [← hbigstep] at hbridge
      have hstep : walkWeightVec G D r g (k + 1) v * ((D : ℝ) ^ r) ^ (k + 1) =
          ∑ c : Fin (D ^ r),
            g v * (walkWeightVec G D r g k (bigstep v c) * ((D : ℝ) ^ r) ^ k) := by
        show (weightVec g (((normalizedAdj G D) ^ r) (walkWeightVec G D r g k)) v) *
            ((D : ℝ) ^ r) ^ (k + 1) = _
        rw [weightVec_apply]
        have hsum : ∑ c : Fin (D ^ r),
            g v * (walkWeightVec G D r g k (bigstep v c) * ((D : ℝ) ^ r) ^ k) =
              (g v * ((D : ℝ) ^ r) ^ k) *
                ∑ c : Fin (D ^ r), walkWeightVec G D r g k (bigstep v c) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun c _ => by ring)
        rw [hsum, hbridge, pow_succ]
        ring
      rw [hstep]
      have hinner : ∀ c : Fin (D ^ r),
          g v * (walkWeightVec G D r g k (bigstep v c) * ((D : ℝ) ^ r) ^ k) =
            ∑ cs : Fin k → Fin (D ^ r),
              g v * ∏ j : Fin (k + 1), g (walkVertex bigstep (bigstep v c) cs j) := by
        intro c
        rw [ih (bigstep v c), Finset.mul_sum]
      simp_rw [hinner]
      rw [(Fintype.sum_prod_type
        (f := fun p : Fin (D ^ r) × (Fin k → Fin (D ^ r)) =>
          g v * ∏ j : Fin (k + 1), g (walkVertex bigstep (bigstep v p.1) p.2 j))).symm]
      apply Fintype.sum_equiv (finSuccSplitEquiv (Fin (D ^ r)) k).symm
      intro p
      obtain ⟨c, cs⟩ := p
      show g v * ∏ j : Fin (k + 1), g (walkVertex bigstep (bigstep v c) cs j)
          = ∏ j : Fin (k + 2), g (walkVertex bigstep v
              ((finSuccSplitEquiv (Fin (D ^ r)) k).symm (c, cs)) j)
      have hcons : (finSuccSplitEquiv (Fin (D ^ r)) k).symm (c, cs) = Fin.cons c cs := rfl
      have hprod : (∏ j : Fin (k + 2), g (walkVertex bigstep v (Fin.cons c cs) j))
          = g v * ∏ j : Fin (k + 1), g (walkVertex bigstep (bigstep v c) cs j) := by
        rw [Fin.prod_univ_succ, walkVertex_zero']
        congr 1
      rw [hcons, hprod]

/-! ### The reweighted operator estimate

`PCP.restrictedOperator_norm_le` bounds `‖P_A M^r x‖` for `x` supported on `A` by
`(Pr[A] + (lam/D)^r)·‖x‖`; the `Pr[A]` there is the norm of the *restricted top eigenvector*,
produced by a Cauchy–Schwarz step. Replacing the projection by `diag g` replaces that quantity by
`‖diag g · b₀‖ = √(𝔼[g²])`, and no support hypothesis is needed. -/

variable [Nonempty V]

/-- `‖diag g · b₀‖ ≤ Q` whenever `𝔼[g²] ≤ Q²`, for the all-ones-aligned unit top eigenvector `b₀`
of a signed spectral-gap witness (`b₀ v = topScale` for every `v`, and `topScale²·|V| = 1`). -/
theorem norm_weightVec_topEigenvector_le {S : Type} (G : PCP.Dinur.ConstraintGraph V S)
    {D : ℕ} {lam : ℝ} (W : SignedSpectralGapWitness G D lam)
    {g : V → ℝ} {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ : Probability.avg (fun v => (g v) ^ 2) ≤ Q ^ 2) :
    ‖weightVec g
        ((G.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ : EuclideanSpace ℝ V))‖ ≤ Q := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hb0 : ∀ v : V,
      (G.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ : EuclideanSpace ℝ V) v
        = W.topScale := by
    intro v
    rw [W.top_eigenvector_signed]
    simp
  refine le_of_sq_le_sq_nonneg hQ0 ?_
  rw [euclideanNorm_sq]
  have hterm : ∀ v : V,
      (weightVec g (G.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ :
          EuclideanSpace ℝ V) v) ^ 2 = W.topScale ^ 2 * (g v) ^ 2 := by
    intro v
    rw [weightVec_apply, hb0 v]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have havg : Probability.avg (fun v => (g v) ^ 2)
      = (∑ v : V, (g v) ^ 2) / (Fintype.card V : ℝ) := rfl
  rw [havg, div_le_iff₀ hcard] at hQ
  have hmul := mul_le_mul_of_nonneg_left hQ (sq_nonneg W.topScale)
  calc W.topScale ^ 2 * (∑ v : V, (g v) ^ 2)
      ≤ W.topScale ^ 2 * (Q ^ 2 * (Fintype.card V : ℝ)) := hmul
    _ = Q ^ 2 * (W.topScale ^ 2 * (Fintype.card V : ℝ)) := by ring
    _ = Q ^ 2 := by rw [W.top_scale_sq, mul_one]

set_option maxHeartbeats 1000000 in
/-- **The reweighted operator estimate.** For a weight `g` bounded by `c` in absolute value and
with `𝔼[g²] ≤ Q²`, the operator `diag g ∘ M^r` has norm at most `Q + c·(lam/D)^r`.

This is the exact analogue of `PCP.restrictedOperator_norm_le`. The decomposition is the same:
`M^r` fixes the top eigenvector `b₀` and contracts its orthogonal complement by `(lam/D)^r`. -/
theorem norm_weightVec_normalizedAdj_pow_le {S : Type} (G : PCP.Dinur.ConstraintGraph V S)
    {D : ℕ} {lam : ℝ} (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ)
    {g : V → ℝ} {c Q : ℝ} (hc : 0 ≤ c) (hg : ∀ v, |g v| ≤ c) (hQ0 : 0 ≤ Q)
    (hQ : Probability.avg (fun v => (g v) ^ 2) ≤ Q ^ 2) (y : EuclideanSpace ℝ V) :
    ‖weightVec g (((normalizedAdj G D) ^ r) y)‖ ≤ (Q + c * (lam / (D : ℝ)) ^ r) * ‖y‖ := by
  classical
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  set b0 : EuclideanSpace ℝ V :=
      (G.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ : EuclideanSpace ℝ V) with hb0def
  set κ : ℝ := (⟪b0, y⟫ : ℝ) with hκdef
  set ypar : EuclideanSpace ℝ V := κ • b0 with hypardef
  set yperp : EuclideanSpace ℝ V := y - ypar with hyperpdef
  have hsplit : y = ypar + yperp := by rw [hyperpdef]; abel
  have hnormsq_b0 : (‖b0‖ : ℝ) ^ 2 = 1 := normSq_eigenvectorBasis G W.i₀
  have hb0norm : ‖b0‖ = 1 := by
    have h0 : (0 : ℝ) ≤ ‖b0‖ := norm_nonneg _
    have hfac : (‖b0‖ - 1) * (‖b0‖ + 1) = 0 := by nlinarith [hnormsq_b0]
    rcases mul_eq_zero.mp hfac with h1 | h1 <;> linarith
  have hbb : (⟪b0, b0⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hnormsq_b0]
  have heigC : G.eigenCoord yperp W.i₀ = 0 := by
    have hunfold : G.eigenCoord yperp W.i₀ = (⟪b0, yperp⟫ : ℝ) := rfl
    rw [hunfold, hyperpdef, inner_sub_right, hypardef, real_inner_smul_right, hbb, ← hκdef]
    ring
  have hb0perp : (⟪b0, yperp⟫ : ℝ) = 0 := heigC
  have hdecay : ‖((normalizedAdj G D) ^ r) yperp‖ ≤ (lam / (D : ℝ)) ^ r * ‖yperp‖ :=
    normalizedAdj_pow_perp_norm_le G D lam W.lam_nonneg W.gap_lt.le W.i₀ W.gap yperp heigC r
  have hMb0r : ((normalizedAdj G D) ^ r) b0 = b0 := by
    have heig : ((normalizedAdj G D) ^ r) b0 =
        (G.eigenvalues W.i₀ / (D : ℝ)) ^ r • b0 := normalizedAdj_pow_eigen G D W.i₀ r
    rw [heig, W.top_eigenvalue, div_self hDne, one_pow, one_smul]
  have hMypar : ((normalizedAdj G D) ^ r) ypar = ypar := by
    rw [hypardef, map_smul, hMb0r]
  have hMy : ((normalizedAdj G D) ^ r) y = ypar + ((normalizedAdj G D) ^ r) yperp := by
    rw [hsplit, map_add, hMypar]
  have horth : (⟪ypar, yperp⟫ : ℝ) = 0 := by
    rw [hypardef, real_inner_smul_left, hb0perp, mul_zero]
  have hpyth : ‖y‖ ^ 2 = ‖ypar‖ ^ 2 + ‖yperp‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]; ring
  have hyperp_le : ‖yperp‖ ≤ ‖y‖ := by
    refine le_of_sq_le_sq_nonneg (norm_nonneg _) ?_
    nlinarith [sq_nonneg ‖ypar‖, hpyth]
  have hκ_le : |κ| ≤ ‖y‖ := by
    have h := abs_real_inner_le_norm b0 y
    rw [hb0norm, one_mul, ← hκdef] at h
    exact h
  have hQb0 : ‖weightVec g b0‖ ≤ Q := norm_weightVec_topEigenvector_le G W hQ0 hQ
  have hlamnn : (0 : ℝ) ≤ (lam / (D : ℝ)) ^ r :=
    pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
  have hA : ‖κ • weightVec g b0‖ ≤ ‖y‖ * Q := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |κ| * ‖weightVec g b0‖ ≤ ‖y‖ * ‖weightVec g b0‖ :=
          mul_le_mul_of_nonneg_right hκ_le (norm_nonneg _)
      _ ≤ ‖y‖ * Q := mul_le_mul_of_nonneg_left hQb0 (norm_nonneg _)
  have hB : ‖weightVec g (((normalizedAdj G D) ^ r) yperp)‖
      ≤ c * ((lam / (D : ℝ)) ^ r * ‖y‖) := by
    refine le_trans (norm_weightVec_le hc hg _) ?_
    have h1 : ‖((normalizedAdj G D) ^ r) yperp‖ ≤ (lam / (D : ℝ)) ^ r * ‖y‖ :=
      le_trans hdecay (mul_le_mul_of_nonneg_left hyperp_le hlamnn)
    exact mul_le_mul_of_nonneg_left h1 hc
  have hsum : ‖weightVec g (((normalizedAdj G D) ^ r) y)‖
      ≤ ‖κ • weightVec g b0‖ + ‖weightVec g (((normalizedAdj G D) ^ r) yperp)‖ := by
    rw [hMy, weightVec_add, hypardef, weightVec_smul]
    exact norm_add_le _ _
  have hfin : (Q + c * (lam / (D : ℝ)) ^ r) * ‖y‖
      = ‖y‖ * Q + c * ((lam / (D : ℝ)) ^ r * ‖y‖) := by ring
  rw [hfin]
  linarith

/-- The geometric decay of `‖walkWeightVec … k‖` at rate `Q + c·(lam/D)^r`. -/
theorem norm_walkWeightVec_le {S : Type} (G : PCP.Dinur.ConstraintGraph V S)
    {D : ℕ} {lam : ℝ} (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ)
    {g : V → ℝ} {c Q : ℝ} (hc : 0 ≤ c) (hg : ∀ v, |g v| ≤ c) (hQ0 : 0 ≤ Q)
    (hQ : Probability.avg (fun v => (g v) ^ 2) ≤ Q ^ 2) (k : ℕ) :
    ‖walkWeightVec G D r g k‖
      ≤ (Q + c * (lam / (D : ℝ)) ^ r) ^ k * ‖walkWeightVec G D r g 0‖ := by
  have hlamnn : (0 : ℝ) ≤ (lam / (D : ℝ)) ^ r :=
    pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
  have hβ0 : (0 : ℝ) ≤ Q + c * (lam / (D : ℝ)) ^ r := by nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
      have hstep : ‖walkWeightVec G D r g (k + 1)‖
          ≤ (Q + c * (lam / (D : ℝ)) ^ r) * ‖walkWeightVec G D r g k‖ := by
        show ‖weightVec g (((normalizedAdj G D) ^ r) (walkWeightVec G D r g k))‖ ≤ _
        exact norm_weightVec_normalizedAdj_pow_le G W hDpos r hc hg hQ0 hQ _
      calc ‖walkWeightVec G D r g (k + 1)‖
          ≤ (Q + c * (lam / (D : ℝ)) ^ r) * ‖walkWeightVec G D r g k‖ := hstep
        _ ≤ (Q + c * (lam / (D : ℝ)) ^ r) *
              ((Q + c * (lam / (D : ℝ)) ^ r) ^ k * ‖walkWeightVec G D r g 0‖) :=
            mul_le_mul_of_nonneg_left ih hβ0
        _ = (Q + c * (lam / (D : ℝ)) ^ r) ^ (k + 1) * ‖walkWeightVec G D r g 0‖ := by ring

omit [DecidableEq V] in
/-- Cauchy–Schwarz in the square-root-free form `(𝔼 x)²·|V| ≤ ‖x‖²`. -/
theorem sq_avg_mul_card_le (x : EuclideanSpace ℝ V) :
    (Probability.avg (fun v => x v)) ^ 2 * (Fintype.card V : ℝ) ≤ ‖x‖ ^ 2 := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hCS : (∑ v : V, x v) ^ 2 ≤ (Fintype.card V : ℝ) * ∑ v : V, (x v) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset V)) (f := fun v => x v))
  have havg : Probability.avg (fun v => x v) = (∑ v : V, x v) / (Fintype.card V : ℝ) := rfl
  rw [havg, euclideanNorm_sq, div_pow]
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [hCS, hcard]

/-- `‖walkWeightVec … 0‖² = |V|·𝔼[g²]`, so it is at most `|V|·Q²`. -/
theorem sq_norm_walkWeightVec_zero_le {S : Type} (G : PCP.Dinur.ConstraintGraph V S)
    (D r : ℕ) {g : V → ℝ} {Q : ℝ} (hQ : Probability.avg (fun v => (g v) ^ 2) ≤ Q ^ 2) :
    ‖walkWeightVec G D r g 0‖ ^ 2 ≤ (Fintype.card V : ℝ) * Q ^ 2 := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hval : ‖walkWeightVec G D r g 0‖ ^ 2 = ∑ v : V, (g v) ^ 2 := by
    show ‖weightVec g (indicatorVec (Finset.univ : Finset V))‖ ^ 2 = _
    rw [euclideanNorm_sq]
    exact Finset.sum_congr rfl (fun v _ => by rw [weightVec_apply, indicatorVec_apply]; simp)
  have havg : Probability.avg (fun v => (g v) ^ 2)
      = (∑ v : V, (g v) ^ 2) / (Fintype.card V : ℝ) := rfl
  rw [havg, div_le_iff₀ hcard] at hQ
  rw [hval]
  linarith [hQ]

/-- **The mean of the weighted walk vector.** `|𝔼_v walkWeightVec … k v| ≤ (Q + c·(lam/D)^r)^k·Q`.
This is the whole spectral input to the tail bound. -/
theorem abs_avg_walkWeightVec_le {S : Type} (G : PCP.Dinur.ConstraintGraph V S)
    {D : ℕ} {lam : ℝ} (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ)
    {g : V → ℝ} {c Q : ℝ} (hc : 0 ≤ c) (hg : ∀ v, |g v| ≤ c) (hQ0 : 0 ≤ Q)
    (hQ : Probability.avg (fun v => (g v) ^ 2) ≤ Q ^ 2) (k : ℕ) :
    |Probability.avg (fun v => walkWeightVec G D r g k v)|
      ≤ (Q + c * (lam / (D : ℝ)) ^ r) ^ k * Q := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlamnn : (0 : ℝ) ≤ (lam / (D : ℝ)) ^ r :=
    pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
  have hβ0 : (0 : ℝ) ≤ Q + c * (lam / (D : ℝ)) ^ r := by nlinarith
  have hβk : (0 : ℝ) ≤ (Q + c * (lam / (D : ℝ)) ^ r) ^ k := pow_nonneg hβ0 k
  have hdecay := norm_walkWeightVec_le G W hDpos r hc hg hQ0 hQ k
  have hzero := sq_norm_walkWeightVec_zero_le G D r hQ
  refine le_of_sq_le_sq_nonneg (mul_nonneg hβk hQ0) ?_
  rw [sq_abs]
  have hCS := sq_avg_mul_card_le (walkWeightVec G D r g k)
  have hsq : ‖walkWeightVec G D r g k‖ ^ 2
      ≤ ((Q + c * (lam / (D : ℝ)) ^ r) ^ k) ^ 2 * ‖walkWeightVec G D r g 0‖ ^ 2 := by
    have h1 : (0 : ℝ) ≤ ‖walkWeightVec G D r g k‖ := norm_nonneg _
    nlinarith [hdecay, norm_nonneg (walkWeightVec G D r g 0), hβk]
  have hchain : (Probability.avg (fun v => walkWeightVec G D r g k v)) ^ 2 * (Fintype.card V : ℝ)
      ≤ ((Q + c * (lam / (D : ℝ)) ^ r) ^ k) ^ 2 * ((Fintype.card V : ℝ) * Q ^ 2) := by
    refine le_trans hCS (le_trans hsq ?_)
    exact mul_le_mul_of_nonneg_left hzero (sq_nonneg _)
  have hgoal : ((Q + c * (lam / (D : ℝ)) ^ r) ^ k) ^ 2 * ((Fintype.card V : ℝ) * Q ^ 2)
      = (((Q + c * (lam / (D : ℝ)) ^ r) ^ k) * Q) ^ 2 * (Fintype.card V : ℝ) := by ring
  rw [hgoal] at hchain
  exact le_of_mul_le_mul_right (by linarith) hcard

/-! ### From the walk vector to the walk's own probability space -/

/-- **The weighted-product expectation along the walk.** The `PoweredSample` average of the product
of `g` along the length-`(k+1)` walk is the vertex average of `walkWeightVec … k`. This is the exact
analogue of the `heventProb_eq` step inside `PCP.expanderWalk_restrictedHit_le`. -/
theorem avg_poweredWalk_prod_eq {S : Type} (G : PCP.Dinur.ConstraintGraph V S) {D : ℕ}
    (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D) (r : ℕ) (g : V → ℝ) (k : ℕ) :
    Probability.avg (fun ω : PoweredSample V D r (k + 1) =>
        ∏ j : Fin (k + 1), g (poweredQueries (nbrStep G hreg) ω j))
      = Probability.avg (fun v : V => walkWeightVec G D r g k v) := by
  classical
  have hcardnat := card_poweredSample (Rand := V) D r (k + 1)
  simp only [Nat.add_sub_cancel] at hcardnat
  have hcard : (Fintype.card (PoweredSample V D r (k + 1)) : ℝ)
      = (Fintype.card V : ℝ) * ((D : ℝ) ^ r) ^ k := by
    rw [hcardnat]; push_cast; ring
  have hDrpos : (0 : ℝ) < ((D : ℝ) ^ r) ^ k := by
    have : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
    positivity
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hnum : (∑ ω : PoweredSample V D r (k + 1),
        ∏ j : Fin (k + 1), g (poweredQueries (nbrStep G hreg) ω j))
      = (∑ v : V, walkWeightVec G D r g k v) * ((D : ℝ) ^ r) ^ k := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    exact (walkWeightVec_eq_prodWalk G hreg hDpos r g k v).symm
  unfold Probability.avg
  rw [hcard, hnum]
  field_simp

/-! ### The Markov step and the two-valued weight -/

omit [DecidableEq V] [Fintype V] [Nonempty V] in
/-- Markov's inequality for the finite uniform probability `Probability.eventProb`. -/
theorem eventProb_le_avg_div {Ω : Type*} [Fintype Ω] (Z : Ω → ℝ) (hZ : ∀ ω, 0 ≤ Z ω)
    {c : ℝ} (hc : 0 < c) :
    Probability.eventProb (fun ω => c ≤ Z ω) ≤ Probability.avg Z / c := by
  classical
  have hEq : Probability.eventProb (fun ω => c ≤ Z ω)
      = Probability.avg (fun ω => if c ≤ Z ω then (1 : ℝ) else 0) := by
    unfold Probability.eventProb
    congr 1
  have hpt : ∀ ω : Ω, (if c ≤ Z ω then (1 : ℝ) else 0) ≤ c⁻¹ * Z ω := by
    intro ω
    by_cases h : c ≤ Z ω
    · have hone : (if c ≤ Z ω then (1 : ℝ) else 0) = 1 := by simp [h]
      rw [hone, inv_mul_eq_div, le_div_iff₀ hc, one_mul]
      exact h
    · have hzero : (if c ≤ Z ω then (1 : ℝ) else 0) = 0 := by simp [h]
      rw [hzero]
      have := hZ ω
      positivity
  have h2 := Probability.avg_le_avg hpt
  rw [Probability.avg_mul_left] at h2
  rw [hEq, div_eq_inv_mul]
  exact h2

omit [DecidableEq V] [Fintype V] [Nonempty V] in
/-- For a `{0,1}`-valued family `u`, the product `∏ (2 - u j)` is `2` raised to the number of
zeros, hence at least `2^m` whenever `m` plus the number of ones fits inside the index set. -/
theorem pow_le_prod_two_sub {ι : Type*} [Fintype ι] (u : ι → ℝ) (hu : ∀ j, u j = 0 ∨ u j = 1)
    {m : ℕ} (hm : (m : ℝ) + ∑ j, u j ≤ (Fintype.card ι : ℝ)) :
    (2 : ℝ) ^ m ≤ ∏ j, (2 - u j) := by
  classical
  set Sset := (Finset.univ.filter (fun j => u j = 1)) with hSset
  have hones : ∀ j ∈ Sset, u j = 1 := fun j hj => (Finset.mem_filter.mp hj).2
  have hzeros : ∀ j ∈ Finset.univ \ Sset, u j = 0 := by
    intro j hj
    have hne : u j ≠ 1 := by
      intro h
      exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    rcases hu j with h | h
    · exact h
    · exact absurd h hne
  have hsum : (∑ j, u j) = (Sset.card : ℝ) := by
    rw [← Finset.sum_sdiff (Finset.subset_univ Sset)]
    rw [Finset.sum_congr rfl hzeros, Finset.sum_congr rfl hones]
    simp
  have hprod : ∏ j, (2 - u j) = (2 : ℝ) ^ ((Finset.univ \ Sset).card) := by
    rw [← Finset.prod_sdiff (Finset.subset_univ Sset)]
    have h1 : ∀ j ∈ Finset.univ \ Sset, (2 : ℝ) - u j = 2 := by
      intro j hj; rw [hzeros j hj]; ring
    have h2 : ∀ j ∈ Sset, (2 : ℝ) - u j = 1 := by
      intro j hj; rw [hones j hj]; norm_num
    rw [Finset.prod_congr rfl h1, Finset.prod_congr rfl h2, Finset.prod_const,
      Finset.prod_const_one, mul_one]
  have hcardle : m + Sset.card ≤ Fintype.card ι := by
    rw [hsum] at hm
    exact_mod_cast hm
  have hmle : m ≤ (Finset.univ \ Sset).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    omega
  rw [hprod]
  exact pow_le_pow_right₀ (by norm_num) hmle

omit [DecidableEq V] [Fintype V] [Nonempty V] in
/-- The numeric core of the tail bound: `β^{8u-1} / 2^{7u} ≤ (1/2)^u` for `1 ≤ β ≤ 81/50`, because
`(81/50)^8 ≤ 64`. -/
theorem betaPow_div_two_pow_le {β : ℝ} (hβ1 : 1 ≤ β) (hβ : β ≤ 81 / 50) (u : ℕ) :
    β ^ (8 * u - 1) / (2 : ℝ) ^ (7 * u) ≤ ((1 : ℝ) / 2) ^ u := by
  have hβ0 : (0 : ℝ) ≤ β := by linarith
  have h1 : β ^ (8 * u - 1) ≤ β ^ (8 * u) := pow_le_pow_right₀ hβ1 (by omega)
  have h2 : β ^ (8 * u) = (β ^ 8) ^ u := pow_mul β 8 u
  have h3 : (2 : ℝ) ^ (7 * u) = (128 : ℝ) ^ u := by rw [pow_mul]; norm_num
  have h4 : β ^ 8 ≤ 64 := by
    have := pow_le_pow_left₀ hβ0 hβ 8
    have h81 : ((81 : ℝ) / 50) ^ 8 ≤ 64 := by norm_num
    linarith
  have hden : (0 : ℝ) < (2 : ℝ) ^ (7 * u) := by positivity
  have h5 : ((1 : ℝ) / 2) ^ u * (2 : ℝ) ^ (7 * u) = (64 : ℝ) ^ u := by
    rw [h3, ← mul_pow]; norm_num
  rw [div_le_iff₀ hden, h5]
  calc β ^ (8 * u - 1) ≤ (β ^ 8) ^ u := by rw [← h2]; exact h1
    _ ≤ (64 : ℝ) ^ u := pow_le_pow_left₀ (by positivity) h4 u

/-! ### The tail bound -/

set_option maxHeartbeats 1000000 in
/-- **The one-sided indicator tail for the powered expander walk.**

For a `{0,1}`-valued `f` of mean at least `1/2` on the vertex set, `(lam/D)^r ≤ 1/100`, and a
walk length `t > 0` divisible by `8`, the probability that the length-`t` powered walk sees
`f = 1` on at most a `1/8` fraction of its steps is at most `(8/5)·(1/2)^(t/8)`, exponentially
small in `t` and independent of every other parameter.

The proof is Markov's inequality applied to the *product*
`∏ⱼ (2 − f(walkⱼ)) = 2^(#{j : f(walkⱼ)=0})` along the walk. Its expectation is bounded spectrally by
`abs_avg_walkWeightVec_le` at `Q = 8/5` and `c = 2`: the per-step growth rate is
`β = 8/5 + 2·(lam/D)^r ≤ 81/50`, whereas the event forces the product to be at least `2^(7t/8)`,
and `(81/50)^8 ≤ 64 = 128/2` gives the decay `1/2` per eight steps (`betaPow_div_two_pow_le`). -/
theorem poweredWalk_indicatorLowerTail_le {S : Type}
    (G : PCP.Dinur.ConstraintGraph V S) {D : ℕ} {lam : ℝ}
    (hreg : G.IsRegularWithLoops D) (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D)
    {r t : ℕ} (hgap : (lam / (D : ℝ)) ^ r ≤ 1 / 100) (ht : 0 < t) (hdvd : 8 ∣ t)
    (f : V → ℝ) (hf : ∀ v, f v = 0 ∨ f v = 1) (hmean : (1 : ℝ) / 2 ≤ Probability.avg f) :
    Probability.eventProb (fun ω : PoweredSample V D r t =>
        Probability.avg (fun j : Fin t => f (poweredQueries (nbrStep G hreg) ω j)) ≤ 1 / 8)
      ≤ (8 / 5 : ℝ) * ((1 : ℝ) / 2) ^ (t / 8) := by
  classical
  obtain ⟨u, hu⟩ := hdvd
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk8 : k = 8 * u - 1 := by omega
  have hdiv8 : (k + 1) / 8 = u := by omega
  -- The two-valued weight `g = 2 - f`.
  have hgbound : ∀ v : V, |(2 : ℝ) - f v| ≤ 2 := by
    intro v; rcases hf v with h | h <;> rw [h] <;> norm_num
  have hgsq : Probability.avg (fun v : V => ((2 : ℝ) - f v) ^ 2) ≤ ((8 : ℝ) / 5) ^ 2 := by
    have hpt : ∀ v : V, ((2 : ℝ) - f v) ^ 2 = 4 - 3 * f v := by
      intro v; rcases hf v with h | h <;> rw [h] <;> ring
    rw [show (fun v : V => ((2 : ℝ) - f v) ^ 2) = (fun v : V => (4 : ℝ) - 3 * f v) from funext hpt,
      Probability.avg_sub (fun _ : V => (4 : ℝ)) (fun v => 3 * f v), Probability.avg_mul_left, Probability.avg_const]
    nlinarith [hmean]
  have hlamnn : (0 : ℝ) ≤ (lam / (D : ℝ)) ^ r :=
    pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
  have hβ1 : (1 : ℝ) ≤ 8 / 5 + 2 * (lam / (D : ℝ)) ^ r := by linarith
  have hβle : (8 : ℝ) / 5 + 2 * (lam / (D : ℝ)) ^ r ≤ 81 / 50 := by linarith
  -- The spectral bound on the expected weighted product along the walk.
  have hprodavg : Probability.avg (fun ω : PoweredSample V D r (k + 1) =>
      ∏ j : Fin (k + 1), ((2 : ℝ) - f (poweredQueries (nbrStep G hreg) ω j)))
      ≤ ((8 : ℝ) / 5 + 2 * (lam / (D : ℝ)) ^ r) ^ k * (8 / 5) := by
    rw [avg_poweredWalk_prod_eq G hreg hDpos r (fun v => (2 : ℝ) - f v) k]
    refine le_trans (le_abs_self _) ?_
    exact abs_avg_walkWeightVec_le G W hDpos r (by norm_num) hgbound (by norm_num) hgsq k
  -- Markov, at the threshold `2^(7u)`.
  have hZnonneg : ∀ ω : PoweredSample V D r (k + 1),
      0 ≤ ∏ j : Fin (k + 1), ((2 : ℝ) - f (poweredQueries (nbrStep G hreg) ω j)) := by
    intro ω
    refine Finset.prod_nonneg (fun j _ => ?_)
    rcases hf (poweredQueries (nbrStep G hreg) ω j) with h | h <;> rw [h] <;> norm_num
  have hthreshpos : (0 : ℝ) < (2 : ℝ) ^ (7 * u) := by positivity
  have hmarkov := eventProb_le_avg_div
    (Z := fun ω : PoweredSample V D r (k + 1) =>
      ∏ j : Fin (k + 1), ((2 : ℝ) - f (poweredQueries (nbrStep G hreg) ω j)))
    hZnonneg hthreshpos
  -- The event inclusion: few `1`s along the walk forces a large product.
  have hmono : Probability.eventProb (fun ω : PoweredSample V D r (k + 1) =>
      Probability.avg (fun j : Fin (k + 1) => f (poweredQueries (nbrStep G hreg) ω j)) ≤ 1 / 8)
      ≤ Probability.eventProb (fun ω : PoweredSample V D r (k + 1) =>
        (2 : ℝ) ^ (7 * u) ≤
          ∏ j : Fin (k + 1), ((2 : ℝ) - f (poweredQueries (nbrStep G hreg) ω j))) := by
    refine Probability.eventProb_mono (fun ω hω => ?_)
    refine pow_le_prod_two_sub _ (fun j => hf _) ?_
    have hcardfin : (Fintype.card (Fin (k + 1)) : ℝ) = ((k : ℝ) + 1) := by simp
    have hkpos : (0 : ℝ) < ((k : ℝ) + 1) := by positivity
    have havg : Probability.avg (fun j : Fin (k + 1) => f (poweredQueries (nbrStep G hreg) ω j))
        = (∑ j : Fin (k + 1), f (poweredQueries (nbrStep G hreg) ω j)) / ((k : ℝ) + 1) := by
      unfold Probability.avg; simp
    rw [havg, div_le_iff₀ hkpos] at hω
    rw [hcardfin]
    have hku : ((k : ℝ) + 1) = 8 * (u : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = ((8 * u : ℕ) : ℝ) := by rw [hu]
      push_cast at this
      linarith
    push_cast
    linarith [hω, hku]
  refine le_trans hmono (le_trans hmarkov ?_)
  rw [hdiv8]
  have hb := betaPow_div_two_pow_le hβ1 hβle u
  rw [div_le_iff₀ hthreshpos] at hb
  rw [div_le_iff₀ hthreshpos]
  have hkrw : ((8 : ℝ) / 5 + 2 * (lam / (D : ℝ)) ^ r) ^ k
      = ((8 : ℝ) / 5 + 2 * (lam / (D : ℝ)) ^ r) ^ (8 * u - 1) := by rw [hk8]
  rw [hkrw] at hprodavg
  nlinarith [hprodavg, hb, hthreshpos]

end WalkWeights

/-! ## From the tail bound to a walk length

`poweredWalk_indicatorLowerTail_le` gives `≤ (8/5)·(1/2)^(t/8)`, which is at most `ε` already at
`t = 1024·terminalSoundnessFactor ε`. -/

/-- `2·exp(−t/512) ≤ (1/2)^Λ` at `t = 1024·Λ`, for every `Λ ≥ 1`. -/
theorem two_mul_exp_le_half_pow {Λ : ℕ} (hΛ : 0 < Λ) :
    2 * Real.exp (-(((1 : ℝ) / 4) ^ 2 * ((1024 * Λ : ℕ) : ℝ)) / 32) ≤ ((1 : ℝ) / 2) ^ Λ := by
  have hΛR : (1 : ℝ) ≤ (Λ : ℝ) := by exact_mod_cast hΛ
  have hcast : (((1024 * Λ : ℕ) : ℝ)) = 1024 * (Λ : ℝ) := by push_cast; ring
  have hexp : -(((1 : ℝ) / 4) ^ 2 * ((1024 * Λ : ℕ) : ℝ)) / 32 = (Λ : ℝ) * (-2) := by
    rw [hcast]; ring
  rw [hexp]
  -- `exp (Λ · (−2)) = (exp (−2))^Λ`, and `exp (−2) ≤ 1/4` since `exp 2 ≥ 4`.
  have hpow : Real.exp ((Λ : ℝ) * (-2)) = (Real.exp (-2)) ^ Λ := by
    rw [← Real.exp_nat_mul]
  have hle : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    have h2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by rw [h2]; nlinarith
    have hprod : Real.exp (-2 : ℝ) * Real.exp (2 : ℝ) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hnn : (0 : ℝ) < Real.exp (-2 : ℝ) := Real.exp_pos _
    nlinarith [h4, hprod, hnn]
  have hmono : (Real.exp (-2 : ℝ)) ^ Λ ≤ ((1 : ℝ) / 4) ^ Λ :=
    pow_le_pow_left₀ (Real.exp_pos _).le hle Λ
  have hsplit : ((1 : ℝ) / 4) ^ Λ = ((1 : ℝ) / 2) ^ Λ * (((1 : ℝ) / 2) ^ Λ) := by
    rw [← mul_pow]; norm_num
  have hhalfle : ((1 : ℝ) / 2) ^ Λ ≤ (1 : ℝ) / 2 := by
    calc ((1 : ℝ) / 2) ^ Λ ≤ ((1 : ℝ) / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hΛ
      _ = (1 : ℝ) / 2 := pow_one _
  have hhalf : (0 : ℝ) < ((1 : ℝ) / 2) ^ Λ := by positivity
  rw [hpow]
  calc 2 * (Real.exp (-2 : ℝ)) ^ Λ ≤ 2 * (((1 : ℝ) / 2) ^ Λ * (((1 : ℝ) / 2) ^ Λ)) := by
        rw [← hsplit]; linarith [hmono]
    _ ≤ 2 * (((1 : ℝ) / 2) ^ Λ * ((1 : ℝ) / 2)) := by nlinarith
    _ = ((1 : ℝ) / 2) ^ Λ := by ring

/-- The *hitting* tail of the same walk length: `(3/4)^(t-1) ≤ (1/2)^Λ` at `t = 1024·Λ`.

`(3/4)³ = 27/64 ≤ 1/2`, and `t - 1 ≥ 3Λ`. -/
theorem three_quarters_pow_le_half_pow {Λ : ℕ} (hΛ : 0 < Λ) :
    ((3 : ℝ) / 4) ^ (1024 * Λ - 1) ≤ ((1 : ℝ) / 2) ^ Λ := by
  have hexp : 3 * Λ ≤ 1024 * Λ - 1 := by omega
  calc ((3 : ℝ) / 4) ^ (1024 * Λ - 1) ≤ ((3 : ℝ) / 4) ^ (3 * Λ) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    _ = (((3 : ℝ) / 4) ^ 3) ^ Λ := by rw [pow_mul]
    _ ≤ ((1 : ℝ) / 2) ^ Λ := by
        apply pow_le_pow_left₀ (by norm_num) (by norm_num)

/-- The indicator tail at `t = 1024·Λ`: `(8/5)·(1/2)^(t/8) = (8/5)·(1/2)^(128Λ) ≤ (1/2)^Λ`. -/
theorem eightFifths_mul_half_pow_le {Λ : ℕ} (hΛ : 0 < Λ) :
    (8 / 5 : ℝ) * ((1 : ℝ) / 2) ^ (1024 * Λ / 8) ≤ ((1 : ℝ) / 2) ^ Λ := by
  have hdiv : 1024 * Λ / 8 = 128 * Λ := by omega
  rw [hdiv]
  have hsplit : ((1 : ℝ) / 2) ^ (128 * Λ) = ((1 : ℝ) / 2) ^ Λ * ((1 : ℝ) / 2) ^ (127 * Λ) := by
    rw [← pow_add]; congr 1; ring
  rw [hsplit]
  have h1 : ((1 : ℝ) / 2) ^ (127 * Λ) ≤ (1 : ℝ) / 2 := by
    calc ((1 : ℝ) / 2) ^ (127 * Λ) ≤ ((1 : ℝ) / 2) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := pow_one _
  have h2 : (0 : ℝ) < ((1 : ℝ) / 2) ^ Λ := by positivity
  have h3 : (0 : ℝ) < ((1 : ℝ) / 2) ^ (127 * Λ) := by positivity
  nlinarith

/-! ## The Chernoff walk sampler

The powered walk of `PCP.Repetition.ExpanderWalkHitter`, at base density `1/2`, together with the
**exponential** one-sided indicator tail at the constant fraction `1/8`. This parallels
`PCP.BGHSV04.goldreichPoweredWalkHitter_of_walkLength_card`, except that the Chebyshev side
condition `2/(t·γ²) ≤ ε` is replaced by `(8/5)·(1/2)^(t/8) ≤ ε`. -/

open PCP in
open PCP.Dinur.ConstraintGraph in
set_option maxHeartbeats 1000000 in
/-- **The Chernoff powered-walk hitter, with the cardinality of its sample space.**

The hitting property is `PCP.expanderWalk_restrictedHit_le`; the tail is
`poweredWalk_indicatorLowerTail_le`, which is why the deviation clause is stated for `{0,1}`-valued
`f` of mean at least `1/2`, the only case
`hitterRepeat_robustSoundnessProb_of_quarter_deviation` uses. -/
theorem chernoffPoweredWalkHitter_of_walkLength_card
    (Rand : Type) [Fintype Rand] [Nonempty Rand]
    {D : ℕ} {lam : ℝ} (hDpos : 0 < D)
    (hwit : ∀ N : ℕ, 2 ≤ N →
      ∃ (G : PCP.Dinur.ConstraintGraph (Fin N) Unit) (_ : G.IsRegularWithLoops D),
        Nonempty (SignedSpectralGapWitness G D lam))
    {r : ℕ} {ε : ℝ}
    (hgap : (lam / (D : ℝ)) ^ r ≤ 1 / 100)
    {t : ℕ} (ht : 0 < t) (hdvd : 8 ∣ t)
    (hwalk : ((3 : ℝ) / 4) ^ (t - 1) ≤ ε)
    (hchern : (8 / 5 : ℝ) * ((1 : ℝ) / 2) ^ (t / 8) ≤ ε) :
    ∃ (Sample : Type) (sampleFintype : Fintype Sample),
      0 < @Fintype.card Sample sampleFintype ∧
        @Fintype.card Sample sampleFintype ≤ Fintype.card Rand * (D ^ r) ^ t ∧
        ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype t (1 / 2) ε,
          ∀ f : Rand → ℝ, (∀ R, f R = 0 ∨ f R = 1) → (1 / 2 : ℝ) ≤ Probability.avg f →
            Probability.eventProb (fun ω : Sample =>
              Probability.avg (fun j : Fin t => f (H.queries ω j)) ≤ 1 / 8) ≤ ε := by
  classical
  have hε0 : (0 : ℝ) ≤ ε := le_trans (by positivity) hchern
  have hquarter : (lam / (D : ℝ)) ^ r ≤ 1 / 4 := by linarith
  have hDrpos : 0 < D ^ r := pow_pos hDpos r
  rcases lt_or_ge (Fintype.card Rand) 2 with hlt | hge
  · -- A single random string: every average is the mean.
    have hcard1 : Fintype.card Rand = 1 := by
      have h1 : 1 ≤ Fintype.card Rand := Fintype.card_pos
      omega
    let e : Unit ≃ Rand := Fintype.equivOfCardEq (by simp [hcard1])
    refine ⟨Unit, inferInstance, by simp, ?_, ?_⟩
    · rw [Fintype.card_unit, hcard1, one_mul]
      exact Nat.one_le_iff_ne_zero.mpr (pow_pos hDrpos t).ne'
    refine ⟨{ queries := fun _ _ => e (), sound := ?_ }, ?_⟩
    · intro A hA
      have hAr : ¬ A (e ()) :=
        PCP.not_of_card_eq_one_eventProb_le_half hcard1 A hA (e ())
      have hmono : Probability.eventProb (fun _ : Unit => ∀ _ : Fin t, A (e ())) ≤
          Probability.eventProb (fun _ : Unit => False) := by
        apply Probability.eventProb_mono
        intro _ h
        exact hAr (h ⟨0, ht⟩)
      exact le_trans (hmono.trans (by simp)) hε0
    · intro f hf hmean
      have havgU : Probability.avg (fun _ : Unit => f (e ())) = Probability.avg f := Probability.avg_equiv e f
      have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
      have hfin : Probability.avg (fun _ : Fin t => f (e ())) = f (e ()) := Probability.avg_const _
      have hpoint : f (e ()) = Probability.avg f := by
        calc f (e ()) = Probability.avg (fun _ : Unit => f (e ())) := (Probability.avg_const _).symm
          _ = Probability.avg f := havgU
      -- With one point the mean is the single value, which is `1` since it is `≥ 1/2`.
      have hone : f (e ()) = 1 := by
        rcases hf (e ()) with h | h
        · rw [h] at hpoint; linarith [hmean, hpoint.symm]
        · exact h
      have hno : ¬ ((1 : ℝ) ≤ 1 / 8) := by norm_num
      refine le_trans (Probability.eventProb_mono (fun _ h => ?_)) (by rw [Probability.eventProb_false]; exact hε0)
      exact hno (by rw [hfin, hone] at h; exact h)
  · set N := Fintype.card Rand with hNdef
    have hNpos : 0 < N := by rw [hNdef]; omega
    obtain ⟨G, hreg, ⟨W⟩⟩ := hwit N hge
    obtain e : Fin N ≃ Rand := Fintype.equivOfCardEq (by rw [Fintype.card_fin])
    refine ⟨PoweredSample (Fin N) D r t, inferInstance, ?_, ?_, ?_⟩
    · rw [card_poweredSample, Fintype.card_fin]
      exact Nat.mul_pos hNpos (pow_pos hDrpos _)
    · rw [card_poweredSample, Fintype.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hDrpos (by omega))
    · refine ⟨{ queries := fun ω j => e (poweredQueries (nbrStep G hreg) ω j), sound := ?_ }, ?_⟩
      · intro A hA
        have hAe : Probability.eventProb (A ∘ e) ≤ 1 / 2 := by
          rwa [Probability.eventProb_equiv e (A ∘ e) A (fun _ => Iff.rfl)]
        have hcore := expanderWalk_restrictedHit_le G hreg W hDpos r t hquarter (A ∘ e) hAe
        exact le_trans hcore hwalk
      · intro f hf hmean
        have havgN : Probability.avg (fun v : Fin N => f (e v)) = Probability.avg f := Probability.avg_equiv e f
        have hmeanN : (1 / 2 : ℝ) ≤ Probability.avg (fun v : Fin N => f (e v)) := by
          rw [havgN]; exact hmean
        have htail := poweredWalk_indicatorLowerTail_le G hreg W hDpos (r := r) (t := t) hgap ht
          hdvd (fun v => f (e v)) (fun v => hf (e v)) hmeanN
        exact le_trans htail hchern

/-! ## The uniform Chernoff walk sampler

Combining `chernoffPoweredWalkHitter_of_walkLength_card` with
`PCP.BGHSV04.exists_uniformSignedSpectralWitness`, whose degree `D` and eigenvalue bound `lam` are
fixed *before* the vertex count, gives one absolute randomness constant `cS` that works for every
randomness space, at walk length `1024·Λ` for any `Λ` with `(1/2)^Λ ≤ ε`. -/

open PCP in
set_option maxHeartbeats 1000000 in
/-- **The randomness-efficient Chernoff sampler used by `exists_terminalSamplerRepeat`.**

There is an absolute constant `cS` such that for every finite nonempty randomness space `Rand`,
every `Λ ≥ 1` and every `ε` with `(1/2)^Λ ≤ ε` there is a hitter sampler of walk length
`t = 1024·Λ` at base density `1/2` and error `ε`, over a sample space at most `2^(cS·t)` times
larger than `Rand`, whose lower tail at the constant fraction `1/8`, for `{0,1}`-valued functions
of mean `≥ 1/2`, is also at most `ε`.

The walk length is `Θ(Λ)`, logarithmic in `1/ε`, and does not depend on the robustness parameter,
because the tail threshold is the constant `1/8` rather than something proportional to `ρ`. -/
theorem exists_chernoffWalkHitter :
    ∃ cS : ℕ, 0 < cS ∧
      ∀ (Rand : Type) [Fintype Rand], Nonempty Rand →
        ∀ (Λ : ℕ) (ε : ℝ), 0 < Λ → ((1 : ℝ) / 2) ^ Λ ≤ ε →
          ∃ (Sample : Type) (sampleFintype : Fintype Sample), Nonempty Sample ∧
            @Fintype.card Sample sampleFintype ≤
              Fintype.card Rand * 2 ^ (cS * (1024 * Λ)) ∧
            ∃ H : @HitterSampler Rand Sample inferInstance sampleFintype (1024 * Λ) (1 / 2) ε,
              ∀ f : Rand → ℝ, (∀ R, f R = 0 ∨ f R = 1) → (1 / 2 : ℝ) ≤ Probability.avg f →
                Probability.eventProb (fun ω : Sample =>
                  Probability.avg (fun j : Fin (1024 * Λ) => f (H.queries ω j)) ≤ 1 / 8) ≤ ε := by
  classical
  obtain ⟨D, lam, hDpos, _hlam0, hlamD, hwit⟩ := PCP.BGHSV04.exists_uniformSignedSpectralWitness
  obtain ⟨r, hr⟩ := PCP.exists_pow_spectralGap_le hDpos hlamD (by norm_num : (0 : ℝ) < 1 / 100)
  refine ⟨Nat.clog 2 (D ^ r) + 1, Nat.succ_pos _, ?_⟩
  intro Rand randFintype hne Λ ε hΛ hεΛ
  have := hne
  have ht : 0 < 1024 * Λ := by omega
  obtain ⟨Sample, sampleFintype, hcardpos, hcardle, H, hdev⟩ :=
    chernoffPoweredWalkHitter_of_walkLength_card Rand hDpos hwit hr ht ⟨128 * Λ, by ring⟩
      (le_trans (three_quarters_pow_le_half_pow hΛ) hεΛ)
      (le_trans (eightFifths_mul_half_pow_le hΛ) hεΛ)
  refine ⟨Sample, sampleFintype, Fintype.card_pos_iff.mp hcardpos, ?_, H, hdev⟩
  refine le_trans hcardle ?_
  -- `(D^r)^t ≤ (2^(clog₂(D^r)+1))^t = 2^(cS·t)`
  have hbase : D ^ r ≤ 2 ^ (Nat.clog 2 (D ^ r) + 1) :=
    le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hstep : (D ^ r) ^ (1024 * Λ) ≤ 2 ^ ((Nat.clog 2 (D ^ r) + 1) * (1024 * Λ)) := by
    calc (D ^ r) ^ (1024 * Λ) ≤ (2 ^ (Nat.clog 2 (D ^ r) + 1)) ^ (1024 * Λ) :=
          Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((Nat.clog 2 (D ^ r) + 1) * (1024 * Λ)) := by rw [← pow_mul]
  exact Nat.mul_le_mul (le_refl _) hstep

/-! ## The robustness preserved by walk repetition

`PCP.BGHSV04.PCPPVerifier.hitterRepeat_localDistToAccept_eq_avg` says the repeated verifier's local
distance is the average of the `t` block distances. Combined with a lower-tail estimate at the
*constant* fraction `1/8`, the probabilistic robustness `ρ` at soundness error `1/2` survives
repetition as `ρ/8`. -/

open PCP.BGHSV04 in
/-- **Robustness under walk repetition**: a lower-tail estimate at the fraction `1/8` for the
sampler, uniform over `{0,1}`-valued functions of mean at least `1/2`, turns
`RobustSoundnessProb ρ (1/2)` into `RobustSoundnessProb (ρ/8) ε` for the repeated verifier.

The conclusion keeps a constant *fraction* of `ρ` rather than subtracting a threshold from it;
compare `PCP.BGHSV04.PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound`, whose
`ρ − γ` would force `γ = ρ/2` and hence `t = Θ(log(1/ε)/ρ²)`. This makes the repetition length
independent of `ρ`.

Proof: let `g` be the indicator of the *good* randomness `{R | ρ < D R}`, so `𝔼g ≥ 1/2` by
`hrobust`, and `ρ·g ≤ D` pointwise. If the repeated local distance `avgⱼ D(walkⱼ)` drops to `ρ/8`
then `avgⱼ g(walkⱼ) ≤ 1/8`, the event `havg` bounds. Since `g` is an indicator, it suffices that
`havg` hold for `{0,1}`-valued `f`, which is what lets `poweredWalk_indicatorLowerTail_le`
supply it. -/
theorem hitterRepeat_robustSoundnessProb_of_quarter_deviation
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand Sample : Type*}
    [Fintype Rand] [Nonempty Rand] [Fintype Sample]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s ε ρ : ℝ}
    {t : ℕ} (ht : 0 < t) (hq : 0 < queryCount)
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hlocal : ∀ x R, Set.Nonempty
      {w : Fin queryCount → Fin (2 ^ answerBits) |
        V.toQueryVerifier.acceptLocal x R w})
    (hρ : 0 < ρ)
    (hrobust : V.RobustSoundnessProb ρ (1 / 2))
    (havg : ∀ f : Rand → ℝ, (∀ R, f R = 0 ∨ f R = 1) → (1 / 2 : ℝ) ≤ Probability.avg f →
      Probability.eventProb (fun ω : Sample =>
        Probability.avg (fun j : Fin t => f (H.queries ω j)) ≤ 1 / 8) ≤ ε) :
    (PCP.BGHSV04.PCPPVerifier.hitterRepeat V H).RobustSoundnessProb (ρ / 8) ε := by
  classical
  intro x y hfar π
  set Dloc : Rand → ℝ := fun R => V.localDistToAccept x (PCP.BGHSV04.combineProof y π) R with hDloc
  set g : Rand → ℝ := fun R => if Dloc R ≤ ρ then 0 else 1 with hgdef
  have hg01 : ∀ R, g R = 0 ∨ g R = 1 := by
    intro R; by_cases h : Dloc R ≤ ρ <;> simp [hgdef, h]
  -- `𝔼 g = 1 − Pr[D ≤ ρ] ≥ 1/2`.
  have hsum : ∀ R : Rand, g R + (if Dloc R ≤ ρ then (1 : ℝ) else 0) = 1 := by
    intro R; by_cases h : Dloc R ≤ ρ <;> simp [hgdef, h]
  have hbad : Probability.eventProb (fun R : Rand => Dloc R ≤ ρ) ≤ 1 / 2 := hrobust x y hfar π
  have hgavg : (1 : ℝ) / 2 ≤ Probability.avg g := by
    have hadd : Probability.avg g + Probability.avg (fun R : Rand => if Dloc R ≤ ρ then (1 : ℝ) else 0) = 1 := by
      rw [← Probability.avg_add]
      rw [show (fun R : Rand => g R + (if Dloc R ≤ ρ then (1 : ℝ) else 0)) = fun _ : Rand => (1 : ℝ)
        from funext hsum]
      exact Probability.avg_const 1
    have hEq : Probability.eventProb (fun R : Rand => Dloc R ≤ ρ) =
        Probability.avg (fun R : Rand => if Dloc R ≤ ρ then (1 : ℝ) else 0) := by
      unfold Probability.eventProb
      congr 1
    rw [hEq] at hbad
    linarith
  -- Pointwise `ρ · g ≤ D`.
  have hpt : ∀ R, ρ * g R ≤ Dloc R := by
    intro R
    by_cases h : Dloc R ≤ ρ
    · have h0 : g R = 0 := by simp [hgdef, h]
      rw [h0, mul_zero]
      exact RobustLTC.distanceToCode_nonneg _ _
    · have h1 : g R = 1 := by simp [hgdef, h]
      rw [h1, mul_one]
      exact (not_le.mp h).le
  refine le_trans (Probability.eventProb_mono ?_) (havg g hg01 hgavg)
  intro ω hω
  -- Rewrite the repeated local distance as the average of block distances.
  rw [PCP.BGHSV04.PCPPVerifier.hitterRepeat_localDistToAccept_eq_avg ht hq V H hlocal x y π ω] at hω
  have hfrac : ρ * Probability.avg (fun j : Fin t => g (H.queries ω j)) ≤
      Probability.avg (fun j : Fin t => Dloc (H.queries ω j)) := by
    rw [← Probability.avg_mul_left]
    exact Probability.avg_le_avg (fun j => hpt (H.queries ω j))
  have h1 : ρ * Probability.avg (fun j : Fin t => g (H.queries ω j)) ≤ ρ / 8 := le_trans hfrac hω
  nlinarith [h1]

end

end
end PCP.BGHSV05
