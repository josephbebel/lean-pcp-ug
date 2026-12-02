import PCP.DinurReingold.NeighborHitter
import PCP.BGHSV04.Transform.ErrorReduction
import PCP.BGHSV04.Transform.SamplerAmplification

/-!
# Averaging deviation for the expander-walk branch enumeration

Let `G` be a `D`-regular constraint graph with loops whose normalized adjacency operator has
second eigenvalue at most `lam / D` in absolute value (a `SignedSpectralGapWitness`). For a seed
`v`, the `D ^ r` branches of the `r`-step walk from `v` are enumerated by
`PCP.iteratedStep (PCP.nbrStep G hreg) r v`. This file proves that the average of a function `f`
over these branches is close to its global average for most seeds:

* `sum_sq_branchAvg_sub_avg_le`: for every real vector `f`,
  `∑_seed (branch average of f at seed - avg f)² ≤ (lam/D)^(2r) ‖f‖²`;
* `branchEnumeration_deviation_eventProb_le`: for `0 ≤ f ≤ 1` and `γ > 0`, the fraction of seeds
  whose branch average deviates from `avg f` by at least `γ` is at most `(lam/D)^(2r) / γ²`.

The proof writes `f` as its average plus a component orthogonal to the top eigenvector, applies
the spectral decay `normalizedAdj_pow_perp_norm_le` to the orthogonal component (as in the proof
of `inner_indicatorVec_normalizedAdj_pow_bound`, but for an arbitrary vector rather than an
indicator), and concludes with the second-moment tail bound
`PCP.BGHSV04.PairwiseIndependent.deviation_eventProb_le_of_second_moment`.

This averaging property is not implied by the hitting property `HittingSetFamily.hit` of the same
enumeration (almost every seed has *some* branch in a dense set). It is the deviation hypothesis
`havg` of `PCP.BGHSV04.PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound` (error
reduction by repetition with a sampler) for the sampler
`(ObliviousSampler.ofHittingSetFamily Fam).toHitterSampler` used in
`PCP.BGHSV04.exists_amplified_pcppVerifier_const`, whose family `Fam` is this branch
enumeration. The last two theorems transfer the bound to that sampler
(`hittingSample_deviation_eventProb_le`) and to the family produced by
`exists_neighborHitterFamily_target_deg_witness`
(`exists_hittingSample_deviation_eventProb_le_of_target_deg`).
-/

namespace PCP.DinurReingold
section

open scoped RealInnerProductSpace
open PCP.Dinur (ConstraintGraph)
open PCP.Dinur.ConstraintGraph

noncomputable section

variable {V S : Type} [DecidableEq V] [Fintype V] [Nonempty V]

omit [Nonempty V] in
/-- **The branch-average of `f` at `seed` is the `r`-th normalized-adjacency iterate of `f` at
`seed`.** The averaging form of `PCP.sum_iteratedStep_eq`: dividing its sum identity by
`D ^ r = Fintype.card (Fin (D ^ r))` turns the raw sum into `Probability.avg`. -/
theorem avg_branch_eq_normalizedAdj_pow_apply
    (G : ConstraintGraph V S) {D : ℕ} (hreg : G.IsRegularWithLoops D) (hDpos : 0 < D) (r : ℕ)
    (f : EuclideanSpace ℝ V) (seed : V) :
    Probability.avg (fun c : Fin (D ^ r) =>
        f (PCP.iteratedStep (PCP.nbrStep G hreg) r seed c)) =
      ((normalizedAdj G D) ^ r) f seed := by
  have hDrne : ((D : ℝ) ^ r) ≠ 0 := pow_ne_zero r (by exact_mod_cast hDpos.ne')
  unfold Probability.avg
  rw [PCP.sum_iteratedStep_eq G hreg hDpos r seed f, Fintype.card_fin]
  push_cast
  field_simp

/-- **Second-moment bound for the branch enumeration.** For every real vector `f`, the squared
deviations of the `r`-step branch averages of `f` from `avg f`, summed over all seeds, are at most
`(lam/D)^(2r) ‖f‖²`. No boundedness assumption on `f` is needed. -/
theorem sum_sq_branchAvg_sub_avg_le
    (G : ConstraintGraph V S) {D : ℕ} {lam : ℝ} (hreg : G.IsRegularWithLoops D)
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ) (f : EuclideanSpace ℝ V) :
    ∑ seed : V,
        (Probability.avg (fun c : Fin (D ^ r) =>
            f (PCP.iteratedStep (PCP.nbrStep G hreg) r seed c)) -
          Probability.avg (fun v : V => f v)) ^ 2
      ≤ (lam / D) ^ (2 * r) * ‖f‖ ^ 2 := by
  classical
  have hDne : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
  -- Decompose `f` along the top eigenvector `b0` and its orthogonal complement.
  set b0 : EuclideanSpace ℝ V :=
      (G.isHermitian_adjCountMatrix.eigenvectorBasis W.i₀ : EuclideanSpace ℝ V) with hb0def
  set c : ℝ := (⟪b0, f⟫ : ℝ) with hcdef
  set fpar : EuclideanSpace ℝ V := c • b0 with hfpardef
  set fperp : EuclideanSpace ℝ V := f - fpar with hfperpdef
  have hsplit : f = fpar + fperp := by rw [hfperpdef]; abel
  have hnormsq_b0 : (‖b0‖ : ℝ) ^ 2 = 1 := normSq_eigenvectorBasis G W.i₀
  have hbb : (⟪b0, b0⟫ : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hnormsq_b0]
  have heigC : G.eigenCoord fperp W.i₀ = 0 := by
    have hunfold : G.eigenCoord fperp W.i₀ = (⟪b0, fperp⟫ : ℝ) := rfl
    rw [hunfold, hfperpdef, inner_sub_right, hfpardef, real_inner_smul_right, hbb, ← hcdef]
    ring
  have hdecay : ‖((normalizedAdj G D) ^ r) fperp‖ ≤ (lam / D) ^ r * ‖fperp‖ :=
    normalizedAdj_pow_perp_norm_le G D lam W.lam_nonneg W.gap_lt.le W.i₀ W.gap fperp heigC r
  have hMb0r : ((normalizedAdj G D) ^ r) b0 = b0 := by
    have heig : ((normalizedAdj G D) ^ r) b0 =
        (G.eigenvalues W.i₀ / (D : ℝ)) ^ r • b0 := normalizedAdj_pow_eigen G D W.i₀ r
    rw [heig, W.top_eigenvalue, div_self hDne, one_pow, one_smul]
  have hMfpar : ((normalizedAdj G D) ^ r) fpar = fpar := by
    have hstep : ((normalizedAdj G D) ^ r) fpar = c • (((normalizedAdj G D) ^ r) b0) := by
      rw [hfpardef]; exact map_smul _ c b0
    rw [hstep, hMb0r, ← hfpardef]
  have hMf : ((normalizedAdj G D) ^ r) f = fpar + ((normalizedAdj G D) ^ r) fperp := by
    rw [hsplit, map_add, hMfpar]
  -- `fpar` is the *constant* function `avg f`: the top eigenvector is `topScale • 𝟙_univ`, so
  -- `fpar = κ • 𝟙_univ` for `κ = topScale² * (Σ f) = (Σ f) / N = avg f`.
  have hb0eq : b0 = W.topScale • (indicatorVec (Finset.univ : Finset V)) :=
    W.top_eigenvector_signed
  have hNreal_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  set Nreal : ℝ := (Fintype.card V : ℝ) with hNrealdef
  set Ssum : ℝ := ∑ v : V, f v with hSsumdef
  have hc_eq : c = W.topScale * Ssum := by
    rw [hcdef, hb0eq, real_inner_smul_left]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    simp only [Pi.star_apply, RCLike.star_def, RCLike.conj_to_real]
    apply Finset.sum_congr rfl
    intro v _
    rw [indicatorVec_apply]
    simp [mul_comm]
  have htopScaleSq : (W.topScale) ^ 2 = 1 / Nreal := by
    rw [eq_div_iff hNreal_pos.ne', hNrealdef]; exact W.top_scale_sq
  set κ : ℝ := c * W.topScale with hκdef
  have hfpareq : fpar = κ • (indicatorVec (Finset.univ : Finset V)) := by
    rw [hfpardef, hb0eq, smul_smul]
  have hκeq : κ = Ssum / Nreal := by
    have h1 : κ = W.topScale ^ 2 * Ssum := by rw [hκdef, hc_eq]; ring
    rw [h1, htopScaleSq]; ring
  have havgf : Probability.avg (fun v : V => f v) = Ssum / Nreal := rfl
  have hfpar_const : ∀ seed : V, fpar seed = Probability.avg (fun v : V => f v) := by
    intro seed
    rw [hfpareq]
    show κ • (indicatorVec (Finset.univ : Finset V)) seed = _
    rw [indicatorVec_apply]
    simp only [Finset.mem_univ, ite_true, smul_eq_mul, mul_one]
    rw [hκeq, havgf]
  -- Pointwise: `(M^r f)(seed) - avg f = (M^r fperp)(seed)`.
  have hMf_apply : ∀ seed : V,
      ((normalizedAdj G D) ^ r) f seed - Probability.avg (fun v : V => f v) =
        ((normalizedAdj G D) ^ r) fperp seed := by
    intro seed
    have hpt : ((normalizedAdj G D) ^ r) f seed =
        fpar seed + ((normalizedAdj G D) ^ r) fperp seed := by
      rw [hMf]; rfl
    rw [hpt, hfpar_const seed]
    ring
  -- Assemble: `Σ_seed (branchAvg seed - avg f)^2 = ‖M^r fperp‖^2 ≤ (lam/D)^(2r) ‖fperp‖^2
  --   ≤ (lam/D)^(2r) ‖f‖^2` (Pythagoras: `fpar ⟂ fperp`).
  have horth : (⟪fpar, fperp⟫ : ℝ) = 0 := by
    have hb0perp : (⟪b0, fperp⟫ : ℝ) = 0 := heigC
    rw [hfpardef, real_inner_smul_left, hb0perp, mul_zero]
  have hpyth : ‖f‖ ^ 2 = ‖fpar‖ ^ 2 + ‖fperp‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]; ring
  have hfperp_le : ‖fperp‖ ≤ ‖f‖ := by
    have hsq : ‖fperp‖ ^ 2 ≤ ‖f‖ ^ 2 := by nlinarith [sq_nonneg ‖fpar‖]
    rw [show ‖fperp‖ = Real.sqrt (‖fperp‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm,
      show ‖f‖ = Real.sqrt (‖f‖ ^ 2) from (Real.sqrt_sq (norm_nonneg _)).symm]
    exact Real.sqrt_le_sqrt hsq
  have hlamr_nonneg : (0 : ℝ) ≤ (lam / D) ^ r :=
    pow_nonneg (div_nonneg W.lam_nonneg (by positivity)) r
  have hMperp_le : ‖((normalizedAdj G D) ^ r) fperp‖ ≤ (lam / D) ^ r * ‖f‖ :=
    le_trans hdecay (mul_le_mul_of_nonneg_left hfperp_le hlamr_nonneg)
  have hMperp_sq_le : ‖((normalizedAdj G D) ^ r) fperp‖ ^ 2 ≤ ((lam / D) ^ r * ‖f‖) ^ 2 := by
    have hnn : 0 ≤ ‖((normalizedAdj G D) ^ r) fperp‖ := norm_nonneg _
    have hnn2 : 0 ≤ (lam / D) ^ r * ‖f‖ := mul_nonneg hlamr_nonneg (norm_nonneg _)
    nlinarith [hMperp_le]
  calc ∑ seed : V,
        (Probability.avg (fun c : Fin (D ^ r) =>
            f (PCP.iteratedStep (PCP.nbrStep G hreg) r seed c)) -
          Probability.avg (fun v : V => f v)) ^ 2
      = ∑ seed : V, (((normalizedAdj G D) ^ r) fperp seed) ^ 2 := by
        apply Finset.sum_congr rfl
        intro seed _
        rw [avg_branch_eq_normalizedAdj_pow_apply G hreg hDpos r f seed, hMf_apply seed]
    _ = ‖((normalizedAdj G D) ^ r) fperp‖ ^ 2 := (norm_sq_eq_sum_coord_sq _).symm
    _ ≤ ((lam / D) ^ r * ‖f‖) ^ 2 := hMperp_sq_le
    _ = (lam / D) ^ (2 * r) * ‖f‖ ^ 2 := by rw [mul_pow, ← pow_mul, Nat.mul_comm r 2]

/-- **Tail bound for the branch enumeration.** For `0 ≤ f ≤ 1` and `γ > 0`, the fraction of seeds
whose `r`-step branch average of `f` differs from `avg f` by at least `γ` is at most
`(lam/D)^(2r) / γ²`.

This specializes `sum_sq_branchAvg_sub_avg_le` to `‖f‖² ≤ |V|` and applies
`PCP.BGHSV04.PairwiseIndependent.deviation_eventProb_le_of_second_moment`. It has the form of the
hypothesis `havg` of `PCPPVerifier.hitterRepeat_robustSoundnessProb_of_deviation_bound`. -/
theorem branchEnumeration_deviation_eventProb_le
    (G : ConstraintGraph V S) {D : ℕ} {lam : ℝ} (hreg : G.IsRegularWithLoops D)
    (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ)
    (f : V → ℝ) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    Probability.eventProb (fun seed : V =>
      γ ≤ |Probability.avg (fun c : Fin (D ^ r) =>
        f (PCP.iteratedStep (PCP.nbrStep G hreg) r seed c)) - Probability.avg f|) ≤
      (lam / D) ^ (2 * r) / γ ^ 2 := by
  classical
  have ht : 0 < D ^ r := pow_pos hDpos r
  set fVec : EuclideanSpace ℝ V := (WithLp.equiv 2 (V → ℝ)).symm f with hfVecdef
  have hfVec_apply : ∀ v : V, fVec v = f v := fun _ => rfl
  have hnormsq_le : ‖fVec‖ ^ 2 ≤ (Fintype.card V : ℝ) := by
    rw [norm_sq_eq_sum_coord_sq]
    calc ∑ v : V, (fVec v) ^ 2 ≤ ∑ _v : V, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro v _
          rw [hfVec_apply]
          nlinarith [(hf v).1, (hf v).2]
      _ = (Fintype.card V : ℝ) := by simp
  have hsecond' :
      Probability.avg (fun seed : V =>
          (Probability.avg (fun c : Fin (D ^ r) =>
              f (PCP.iteratedStep (PCP.nbrStep G hreg) r seed c)) -
            Probability.avg f) ^ 2) ≤
        (lam / D) ^ (2 * r) := by
    have hraw := sum_sq_branchAvg_sub_avg_le G hreg W hDpos r fVec
    simp only [hfVec_apply] at hraw
    have hNreal_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hlamr2_nonneg : (0 : ℝ) ≤ (lam / D) ^ (2 * r) := by
      have := pow_nonneg (div_nonneg W.lam_nonneg (by positivity : (0 : ℝ) ≤ (D : ℝ))) (2 * r)
      simpa using this
    have hcombined :
        (∑ seed : V,
            (Probability.avg (fun c : Fin (D ^ r) =>
                f (PCP.iteratedStep (PCP.nbrStep G hreg) r seed c)) - Probability.avg f) ^ 2) ≤
          (lam / D) ^ (2 * r) * (Fintype.card V : ℝ) :=
      le_trans hraw (mul_le_mul_of_nonneg_left hnormsq_le hlamr2_nonneg)
    show (∑ seed : V,
          (Probability.avg (fun c : Fin (D ^ r) =>
              f (PCP.iteratedStep (PCP.nbrStep G hreg) r seed c)) - Probability.avg f) ^ 2) /
        (Fintype.card V : ℝ) ≤ (lam / D) ^ (2 * r)
    rw [div_le_iff₀ hNreal_pos]
    exact hcombined
  exact PCP.BGHSV04.PairwiseIndependent.deviation_eventProb_le_of_second_moment
    (Rand := V) (Sample := V) ht
    (fun seed c => PCP.iteratedStep (PCP.nbrStep G hreg) r seed c) f hsecond' hγ

/-! ## Reindexing to the sampler `hittingSample`

The sampler of `PCP.BGHSV04.exists_amplified_pcppVerifier_const` is
`PCP.BGHSV04.ObliviousSampler.hittingSample Fam : Rand → Fin k → Rand` for an arbitrary finite
type `Rand`, which reindexes `Fam.F` through `e := Fintype.equivFin Rand`. Since
`Probability.avg` and `Probability.eventProb` are invariant under precomposition with an `Equiv`,
the bound of `branchEnumeration_deviation_eventProb_le` carries over to this sampler. -/

omit [Nonempty V] in
/-- `Probability.avg` does not see reindexing by an `Equiv`. -/
theorem UST.avg_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    Probability.avg (fun a : α => f (e a)) = Probability.avg f := by
  unfold Probability.avg
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e (fun a => f (e a)) f (fun a => rfl)

omit [Nonempty V] in
/-- `Probability.eventProb` does not see reindexing by an `Equiv`. -/
theorem DHK.eventProb_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (E : β → Prop) : Probability.eventProb (fun a : α => E (e a)) = Probability.eventProb E := by
  classical
  unfold Probability.eventProb
  rw [show (fun a : α => if E (e a) then (1 : ℝ) else 0) =
      (fun a : α => (fun b : β => if E b then (1 : ℝ) else 0) (e a)) from rfl]
  exact UST.avg_comp_equiv e (fun b => if E b then (1 : ℝ) else 0)

/-- **Tail bound for the sampler `hittingSample Fam`** when `Fam` is the `r`-step branch
enumeration of `G`: for `0 ≤ f ≤ 1` on `Rand` and `γ > 0`, the fraction of seeds whose sample
average of `f` differs from `avg f` by at least `γ` is at most `(lam/D)^(2r) / γ²`.

Since `hittingSample Fam seed c = e.symm (Fam.F (e seed) c)`, this is
`branchEnumeration_deviation_eventProb_le` composed with the `Equiv`-invariance lemmas above. -/
theorem hittingSample_deviation_eventProb_le
    {Rand : Type} [Fintype Rand] [Nonempty Rand]
    (G : ConstraintGraph (Fin (Fintype.card Rand)) Unit) {D : ℕ} {lam : ℝ}
    (hreg : G.IsRegularWithLoops D) (W : SignedSpectralGapWitness G D lam) (hDpos : 0 < D) (r : ℕ)
    {μ β : ℝ} (Fam : HittingSetFamily (Fintype.card Rand) (Fintype.card Rand) (D ^ r) μ β)
    (hFam : Fam.F = fun i c => PCP.iteratedStep (PCP.nbrStep G hreg) r i c)
    (f : Rand → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {γ : ℝ} (hγ : 0 < γ) :
    Probability.eventProb (fun seed : Rand =>
      γ ≤ |Probability.avg (fun c : Fin (D ^ r) =>
        f (PCP.BGHSV04.ObliviousSampler.hittingSample Fam seed c)) - Probability.avg f|) ≤
      (lam / D) ^ (2 * r) / γ ^ 2 := by
  classical
  set e : Rand ≃ Fin (Fintype.card Rand) := Fintype.equivFin Rand with hedef
  set g : Fin (Fintype.card Rand) → ℝ := fun v => f (e.symm v) with hgdef
  have hg_bounded : ∀ v, 0 ≤ g v ∧ g v ≤ 1 := fun v => hf (e.symm v)
  have hcore := branchEnumeration_deviation_eventProb_le G hreg W hDpos r g hg_bounded hγ
  have hsample : ∀ seed c, PCP.BGHSV04.ObliviousSampler.hittingSample Fam seed c =
      e.symm (PCP.iteratedStep (PCP.nbrStep G hreg) r (e seed) c) := by
    intro seed c
    unfold PCP.BGHSV04.ObliviousSampler.hittingSample
    rw [hFam]
  have havgfg : Probability.avg f = Probability.avg g := by
    have := UST.avg_comp_equiv e.symm f
    rw [hgdef]
    exact this.symm
  have hLHS : (fun seed : Rand =>
      γ ≤ |Probability.avg (fun c : Fin (D ^ r) => f (PCP.BGHSV04.ObliviousSampler.hittingSample Fam seed c)) -
        Probability.avg f|) =
      (fun seed : Rand =>
        (fun v : Fin (Fintype.card Rand) =>
            γ ≤ |Probability.avg (fun c : Fin (D ^ r) =>
              g (PCP.iteratedStep (PCP.nbrStep G hreg) r v c)) - Probability.avg g|)
          (e seed)) := by
    funext seed
    have hpt : Probability.avg (fun c : Fin (D ^ r) =>
        f (PCP.BGHSV04.ObliviousSampler.hittingSample Fam seed c)) =
        Probability.avg (fun c : Fin (D ^ r) =>
          g (PCP.iteratedStep (PCP.nbrStep G hreg) r (e seed) c)) := by
      congr 1
      funext c
      rw [hsample seed c, hgdef]
    rw [hpt, havgfg]
  rw [hLHS,
    DHK.eventProb_comp_equiv e (fun v : Fin (Fintype.card Rand) =>
      γ ≤ |Probability.avg (fun c : Fin (D ^ r) =>
        g (PCP.iteratedStep (PCP.nbrStep G hreg) r v c)) - Probability.avg g|)]
  exact hcore

/-! ## The tail bound for the hitting-set family of `exists_neighborHitterFamily_target_deg`

`exists_amplified_pcppVerifier_const` obtains its `HittingSetFamily` from
`exists_neighborHitterFamily_target_deg`, whose statement does not expose the graph `G`, the
regularity proof and the walk length `r` from which the family is built.
`exists_neighborHitterFamily_target_deg_witness` exposes them, under `2 ≤ N`. Combined with
`hittingSample_deviation_eventProb_le` this gives the deviation hypothesis `havg` of
`hitterRepeat_binaryPCPPVerifier_of_mixed_robustSoundnessProb_of_nonempty_acceptingViews` for
that family. -/

/-- **Hitting-set family with a tail bound.** For `2 ≤ |Rand|`, `μ > 0` and `0 < β < 1` there are
`r`, `lam` and a hitting-set family `Fam` with `hitterDegBase ^ r` samples per seed such that
`hitterDegBase ^ r ≤ hitterDegBase · (1 + 1/(βμ))^hitterDegExp`, `(lam/hitterDegBase)^(2r)/μ ≤ β`,
every point is hit by some `Fam.F j i`, and for every `0 ≤ f ≤ 1` and `γ > 0` the fraction of
seeds whose `hittingSample Fam` average of `f` deviates from `avg f` by at least `γ` is at most
`(lam/hitterDegBase)^(2r) / γ²`. The family is the one of
`exists_neighborHitterFamily_target_deg_witness`, an `r`-step walk enumeration, so
`hittingSample_deviation_eventProb_le` applies to it. -/
theorem exists_hittingSample_deviation_eventProb_le_of_target_deg
    {Rand : Type} [Fintype Rand] [Nonempty Rand] (hN2 : 2 ≤ Fintype.card Rand)
    {μ β : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ (r : ℕ) (lam : ℝ)
      (Fam : HittingSetFamily (Fintype.card Rand) (Fintype.card Rand) (hitterDegBase ^ r) μ β),
      ((hitterDegBase ^ r : ℕ) : ℝ) ≤ (hitterDegBase : ℝ) * (1 + 1 / (β * μ)) ^ hitterDegExp ∧
      (lam / hitterDegBase) ^ (2 * r) / μ ≤ β ∧
      (∀ x : Fin (Fintype.card Rand), ∃ j i, Fam.F j i = x) ∧
      ∀ (f : Rand → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) → ∀ {γ : ℝ}, 0 < γ →
        Probability.eventProb (fun seed : Rand =>
          γ ≤ |Probability.avg (fun c : Fin (hitterDegBase ^ r) =>
            f (PCP.BGHSV04.ObliviousSampler.hittingSample Fam seed c)) - Probability.avg f|) ≤
          (lam / hitterDegBase) ^ (2 * r) / γ ^ 2 := by
  classical
  obtain ⟨k, -, hkbound, Fam, hcov, hwit⟩ :=
    exists_neighborHitterFamily_target_deg_witness (Fintype.card Rand) μ β hμ hβ hβ1
  obtain ⟨lam, G, hreg, W, r, hk, hbound', hFeq⟩ := hwit hN2
  subst hk
  refine ⟨r, lam, Fam, hkbound, hbound', hcov, fun f hf γ hγ => ?_⟩
  have hFeq' : Fam.F = fun i c => PCP.iteratedStep (PCP.nbrStep G hreg) r i c := by
    funext i c
    simpa using hFeq i c
  exact hittingSample_deviation_eventProb_le G hreg W hitterDegBase_pos r Fam hFeq' f hf hγ

end

end
end PCP.DinurReingold
