import UniqueGames.EldanMoshkovitz.DefectAggregation
import UniqueGames.EldanMoshkovitz.AnalyticSpecs
import UniqueGames.EldanMoshkovitz.Frame.TopBridge
import UniqueGames.EldanMoshkovitz.Radial.SphereAggregate
import UniqueGames.EldanMoshkovitz.Taylor.SphereSource
import UniqueGames.EldanMoshkovitz.Taylor.GaussianSource
import UniqueGames.EldanMoshkovitz.ProjectedHermite.Kernel
import UniqueGames.EldanMoshkovitz.ProjectedHermite.DoubleSlab
import UniqueGames.EldanMoshkovitz.ProjectedHermite.EquatorialCovariance
import UniqueGames.EldanMoshkovitz.FixedDegree.One
import UniqueGames.EldanMoshkovitz.FixedDegree.Four
import UniqueGames.EldanMoshkovitz.LowerLeakage.Parity
import UniqueGames.EldanMoshkovitz.LowerLeakage.GenericContraction

/-!
# Restriction-defect estimates for Theorem 1.8 of Eldan–Moshkovitz

Eldan–Moshkovitz, ECCC TR20-093, Theorem 1.8 (proved in §5–6, via Theorem 6.1):

> For any `ε > 0`, for every `0`-homogeneous `f : ℝⁿ → ℝ` with bounded `2`-norm, with probability
> at least `1 − ε` over a uniformly random hyperplane `Θ^⊥`,
> `‖(f|_{Θ^⊥})^{≤ d} − (f^{≤ d})|_{Θ^⊥}‖₂ ≤ O_{d,ε}(1/n)`.

This file proves estimates on the level defect of a restriction that enter the proof:
the frame average of the lower part of the level defect, summed over levels
(`lintegral_sum_lower_levelDefect_le_generic_nsq`); the split of the squared level defect into its
top Hermite component and lower leakage, and the sphere form of the summed top component;
the unrestricted `h₃` term of the quadratic form of Proposition 6.2.1; the finite-`ε` slab
expansions of that quadratic form (`finite_epsilon_quadratic_form_eq_signed_kernel_forms`); and
the pointwise slab limits of Proposition 6.2.3. The concentration statements themselves are in
`UniqueGames.EldanMoshkovitz.ConcentrationFinal`, using the aggregation in
`UniqueGames.EldanMoshkovitz.ConcentrationAnalytic`.

## Two corrections to the statement as printed

1. **The bound must scale with `‖f‖₂`** (`ERRATA.md` E236).  The quantity being bounded is
   homogeneous of degree `1` in `f`, so `≤ O_{d,ε}(1/n)` cannot hold for all `f`: replacing `f`
   by `λ f` scales the left side by `λ`.  The correct statement is `≤ C_{d,ε} · ‖f‖₂ / n`, as in
   `concentration_degree_d`. (Theorem 6.1, from which Theorem 1.8 is deduced, has the same
   issue: `Q_k(f)` is a quadratic form in `f`, so `Q_k(f) = O_k(1/n²)` must read
   `Q_k(f) ≤ C_k ‖f‖₂² / n²`.)

2. **The constant must be quantified before the dimension and before `f`.**  `∃ C, ∀ n, ∀ f, …`
   is the uniform assertion; choosing `C` separately for each dimension and function does
   not assert the same rate. The statements in `UniqueGames.EldanMoshkovitz.ConcentrationFinal`
   bind `C` before the dimension, the law of the hyperplane, and `f`.

Those statements keep their measurability and restriction-`MemLp` hypotheses;
the probability bound also assumes a.e. measurability of the defect norm.

## Encoding a "uniformly random hyperplane"

`UniqueGames.EldanMoshkovitz.Frame.Law` builds the frame law from `Matrix.orthogonalHaar`.
A random hyperplane is represented by a random orthonormal frame: the statements take an
arbitrary probability measure `ν` on `Matrix (Fin m) (Fin n) ℝ` (with `2 ≤ n` and `m + 1 = n`),
subject to

* `ν`-a.e. `A` has orthonormal rows (`IsCoIsometry`), and
* `ν` is invariant under `A ↦ A * Q` for every orthogonal `Q`.

Those two properties characterise the uniform (Haar) measure on the Stiefel manifold of
orthonormal `m`-frames in `ℝⁿ`, whose row space is a uniformly random `m`-dimensional subspace,
i.e. (since `m = n − 1`) a uniformly random hyperplane.  They are properties of `ν`, not
restatements of the conclusion.  The class is inhabited: `exists_isUniformFrameLaw`
exhibits the law of `m` rows of a Haar-random orthogonal matrix, so the hypothesis on `ν` is
satisfiable.

## Integrability side condition

As explained in `UniqueGames.EldanMoshkovitz.Restriction`, restriction to a `γⁿ`-null subspace
is not an `L²` operation, so `MemLp (restrictFun A f) 2 (gaussianPi m)` has to be assumed (it is
automatic when `f` is bounded, e.g. for the `±1`-valued half-space encodings the paper applies
this to).  It appears as the explicit hypothesis `hres`.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators InnerProductSpace Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter
open Gaussian.Hermite

noncomputable section

variable {m n : ℕ}

/-! ## The lower part of the level defect

`UniqueGames.EldanMoshkovitz.LowerLeakage.GenericContraction` gives the frame average of the
same-parity projections of the restricted source.  This section restates it in terms of the
level defect: the opposite-parity projections vanish, and the lower part of a level
defect is the negative of the restricted source projection at every `r < k`. -/

/-- The frame average of `∑_{r<k} ‖P_r(levelDefect k f A)‖²` (the part of the level-`k` defect
below level `k`) is at most `genericTargetLowerAggregateConst k / (n (n+2)) · ‖f‖₂²`, for a
`0`-homogeneous `f` and a uniform frame law `ν`. -/
theorem lintegral_lower_levelDefect_le_generic {m n k : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (genericTargetLowerAggregateConst k /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  have hpoint (A : Matrix (Fin m) (Fin n) ℝ) :
      ∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2 =
        ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2 := by
    rw [norm_sq_lower_levelDefect_eq_filter_even_add A f (hres A)]
    apply Finset.sum_congr rfl
    intro r hr
    rw [levelProjL2_levelDefect_of_lt (Finset.mem_range.1
      (Finset.mem_filter.1 hr).1) f A (hres A)]
    rw [norm_neg]
  calc
    ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
      ∫⁻ A, ENNReal.ofReal
        (∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) ∂ν := by
      apply lintegral_congr
      intro A
      rw [hpoint]
    _ ≤ ENNReal.ofReal (genericTargetLowerAggregateConst k /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) :=
      lintegral_lower_level_generic_frame_le hmn ν hν f hf hhom

/-! ## Summing the lower part over levels

The per-level lower estimate is summed over `k ≤ d` before the top component is introduced.
This controls the lower part of the level defect; the top component is bounded separately. -/

/-- The constant `∑_{k ≤ d} genericTargetLowerAggregateConst k` bounding the lower part of the
level defects summed over the levels `k ≤ d`. -/
def genericTargetLowerTotalConst (d : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (d + 1), genericTargetLowerAggregateConst k

/-- The lower part of the level defects, summed over `k ≤ d`, has frame average at most
`genericTargetLowerTotalConst d / (n (n+2)) · ‖f‖₂²`. -/
theorem lintegral_sum_lower_levelDefect_le_generic {m n d : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1),
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (genericTargetLowerTotalConst d /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
  classical
  let K : Finset ℕ := Finset.range (d + 1)
  let D : ℝ := (n : ℝ) * ((n : ℝ) + 2)
  let N : ℝ := ‖hf.toLp f‖ ^ 2
  have hn : 0 < n := by omega
  have hDpos : 0 < D := by
    dsimp [D]
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hpoint (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
      ∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2 =
        ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2 := by
    rw [norm_sq_lower_levelDefect_eq_filter_even_add A f (hres A)]
    apply Finset.sum_congr rfl
    intro r hr
    rw [levelProjL2_levelDefect_of_lt (Finset.mem_range.1
      (Finset.mem_filter.1 hr).1) f A (hres A)]
    rw [norm_neg]
  have hrel (k r : ℕ) (hr : r ∈ (Finset.range k).filter (fun r => Even (k + r))) :
      ∃ t : ℕ, k = r + 2 * t + 2 := by
    have hr' : r < k := Finset.mem_range.1 (Finset.mem_filter.1 hr).1
    have hparity : Even (k + r) := (Finset.mem_filter.1 hr).2
    have hrle : r ≤ k := Nat.le_of_lt hr'
    have hsame : Even k ↔ Even r := Nat.even_add.1 hparity
    have hdiff : Even (k - r) := (Nat.even_sub hrle).2 hsame
    rcases hdiff with ⟨u, hu⟩
    have hu_pos : 0 < u := by
      by_contra hzero
      have huzero : u = 0 := Nat.eq_zero_of_not_pos hzero
      subst u
      simp at hu
      omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu_pos)
    subst u
    refine ⟨t, ?_⟩
    omega
  have hsource_meas (k r : ℕ)
      (hr : r ∈ (Finset.range k).filter (fun r => Even (k + r))) :
      AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) ν := by
    rcases hrel k r hr with ⟨t, hkt⟩
    have hform : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (genericTargetProjectionForm (barycenter (r + 2 * t + 2) f)
            (A.transpose * A))) :=
      (measurable_genericTargetProjectionForm
        (barycenter (r + 2 * t + 2) f)).ennreal_ofReal.comp
        measurable_transpose_mul_self
    have hae : (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) =ᵐ[ν]
        (fun A : Matrix (Fin m) (Fin n) ℝ =>
          ENNReal.ofReal
            (genericTargetProjectionForm (barycenter (r + 2 * t + 2) f)
              (A.transpose * A))) := by
      filter_upwards [hν.coisometry] with A hA
      obtain ⟨θ, hθ, hAθ⟩ := exists_unit_normal A hmn
      have hnorm :=
        norm_sq_levelProjL2_generic_restrictPoly_levelTruncMv_even_of_normal_eq_projectionForm
          (q := r) (t := t) hmn A hA hθ hAθ f
      simpa [hkt] using congrArg ENNReal.ofReal hnorm
    exact hform.aemeasurable.congr hae.symm
  have hmeas_lower : ∀ k ∈ K, AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ENNReal.ofReal
        (∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2)) ν := by
    intro k hk
    let S : Finset ℕ := (Finset.range k).filter (fun r => Even (k + r))
    have hsource : AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ∑ r ∈ S, ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) ν :=
      Finset.aemeasurable_fun_sum S (fun r hr => hsource_meas k r (by simpa [S] using hr))
    have hae : (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2)) =ᵐ[ν]
        (fun A : Matrix (Fin m) (Fin n) ℝ =>
          ∑ r ∈ S, ENNReal.ofReal
            (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) := by
      filter_upwards [] with A
      rw [hpoint k A]
      rw [ENNReal.ofReal_sum_of_nonneg (fun r hr => sq_nonneg _)]
    exact hsource.congr hae.symm
  have hbound (k : ℕ) (hk : k ∈ K) :
      ∫⁻ A, ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
        ENNReal.ofReal (genericTargetLowerAggregateConst k / D * N) := by
    simpa [D, N] using
      (lintegral_lower_levelDefect_le_generic hmn ν hν f hf hhom hres)
  have hsplit :
      ∫⁻ A, ∑ k ∈ K, ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
        ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν :=
    lintegral_finsetSum' K hmeas_lower
  have hconst_nonneg (k : ℕ) : 0 ≤ genericTargetLowerAggregateConst k := by
    unfold genericTargetLowerAggregateConst
    apply Finset.sum_nonneg
    intro r hr
    unfold genericTargetLowerConst
    positivity
  have hterm_nonneg (k : ℕ) (hk : k ∈ K) :
      0 ≤ genericTargetLowerAggregateConst k / D * N := by
    exact mul_nonneg (div_nonneg (hconst_nonneg k) hDpos.le) (sq_nonneg _)
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
        (∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
        ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν := by
      simpa [K] using hsplit
    _ ≤ ∑ k ∈ K, ENNReal.ofReal (genericTargetLowerAggregateConst k / D * N) := by
      gcongr with k hk
      exact hbound k hk
    _ = ENNReal.ofReal (genericTargetLowerTotalConst d / D * N) := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · congr 1
        dsimp [genericTargetLowerTotalConst, K]
        calc
          (∑ k ∈ Finset.range (d + 1),
              genericTargetLowerAggregateConst k / D * N) =
              (∑ k ∈ Finset.range (d + 1),
                genericTargetLowerAggregateConst k / D) * N := by
            rw [Finset.sum_mul]
          _ = (∑ k ∈ Finset.range (d + 1),
                genericTargetLowerAggregateConst k) / D * N := by
            rw [Finset.sum_div]
      · intro k hk
        exact hterm_nonneg k (by simpa [K] using hk)
    _ = ENNReal.ofReal (genericTargetLowerTotalConst d /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) := by
      rfl

/-- The `1/n²` form of `lintegral_sum_lower_levelDefect_le_generic`: the frame average of the
lower part of the level defects, summed over `k ≤ d`, is at most
`genericTargetLowerTotalConst d · ‖f‖₂² / n²`. -/
theorem lintegral_sum_lower_levelDefect_le_generic_nsq {m n d : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1),
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
      ENNReal.ofReal (genericTargetLowerTotalConst d * ‖hf.toLp f‖ ^ 2 /
        (n : ℝ) ^ 2) := by
  have hn : 0 < n := by omega
  have hC : 0 ≤ genericTargetLowerTotalConst d := by
    unfold genericTargetLowerTotalConst
    apply Finset.sum_nonneg
    intro k hk
    unfold genericTargetLowerAggregateConst
    apply Finset.sum_nonneg
    intro r hr
    unfold genericTargetLowerConst
    positivity
  have hden : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 2) := by
    have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hfrac : genericTargetLowerTotalConst d /
        ((n : ℝ) * ((n : ℝ) + 2)) ≤
      genericTargetLowerTotalConst d / (n : ℝ) ^ 2 := by
    apply div_le_div_of_nonneg_left hC (by positivity)
    exact hden
  have hnorm : 0 ≤ ‖hf.toLp f‖ ^ 2 := sq_nonneg _
  have hreal : genericTargetLowerTotalConst d /
        ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 ≤
      genericTargetLowerTotalConst d / (n : ℝ) ^ 2 * ‖hf.toLp f‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hfrac hnorm
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1),
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν ≤
        ENNReal.ofReal (genericTargetLowerTotalConst d /
          ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2) :=
      lintegral_sum_lower_levelDefect_le_generic hmn ν hν f hf hhom hres
    _ ≤ ENNReal.ofReal (genericTargetLowerTotalConst d * ‖hf.toLp f‖ ^ 2 /
        (n : ℝ) ^ 2) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        genericTargetLowerTotalConst d /
            ((n : ℝ) * ((n : ℝ) + 2)) * ‖hf.toLp f‖ ^ 2 ≤
            genericTargetLowerTotalConst d / (n : ℝ) ^ 2 * ‖hf.toLp f‖ ^ 2 := hreal
        _ = genericTargetLowerTotalConst d * ‖hf.toLp f‖ ^ 2 /
            (n : ℝ) ^ 2 := by ring

/-! ## The exact top/lower split of the integrand

The lower frame estimate controls the second summand below.  This equality is the pointwise
`ℝ≥0∞` form of `norm_sq_levelDefect_eq_top_add_lower`; it keeps the top component separate from
the lower leakage before any frame or sphere integral is taken. -/

theorem levelDefectSq_eq_top_add_lower {m n k : ℕ}
    (f : (Fin n → ℝ) → ℝ)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m))
    (A : Matrix (Fin m) (Fin n) ℝ) :
    levelDefectSq k f hres A =
      ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) +
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r
              (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) := by
  rw [levelDefectSq, norm_sq_levelDefect_eq_top_add_lower]
  exact ENNReal.ofReal_add (sq_nonneg _)
    (Finset.sum_nonneg (fun r _ => sq_nonneg _))

/-- The frame average of the squared level defects, summed over `k ≤ d`, is at most the frame
average of the summed squared top components plus `genericTargetLowerTotalConst d · ‖f‖₂² / n²`
(`lintegral_sum_lower_levelDefect_le_generic_nsq`). No measurability is imposed on the top term:
the lower summand is a.e.-measurable after the same-parity frame reindexing, so
`lintegral_add_left'` splits it from the top integral. -/
theorem lintegral_sum_levelDefectSq_le_top_add_lower {m n d : ℕ}
    (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hhom : IsZeroHomogeneous f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (gaussianPi m)) :
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν ≤
      (∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
        (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν) +
        ENNReal.ofReal (genericTargetLowerTotalConst d * ‖hf.toLp f‖ ^ 2 /
          (n : ℝ) ^ 2) := by
  classical
  let K : Finset ℕ := Finset.range (d + 1)
  have hrel (k r : ℕ) (hr : r ∈ (Finset.range k).filter (fun r => Even (k + r))) :
      ∃ t : ℕ, k = r + 2 * t + 2 := by
    have hr' : r < k := Finset.mem_range.1 (Finset.mem_filter.1 hr).1
    have hparity : Even (k + r) := (Finset.mem_filter.1 hr).2
    have hrle : r ≤ k := Nat.le_of_lt hr'
    have hsame : Even k ↔ Even r := Nat.even_add.1 hparity
    have hdiff : Even (k - r) := (Nat.even_sub hrle).2 hsame
    rcases hdiff with ⟨u, hu⟩
    have hu_pos : 0 < u := by
      by_contra hzero
      have huzero : u = 0 := Nat.eq_zero_of_not_pos hzero
      subst u
      simp at hu
      omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hu_pos)
    subst u
    refine ⟨t, ?_⟩
    omega
  have hsource_eq (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
      ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) =
        ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
          ENNReal.ofReal
            (‖levelProjL2 (n := m) r
              (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2) := by
    have hreal :
        (∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) =
          ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
            ‖levelProjL2 (n := m) r
              (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2 := by
      rw [norm_sq_lower_levelDefect_eq_filter_even_add
        (m := m) (n := n) (k := k) A f (hres A)]
      apply Finset.sum_congr rfl
      intro r hr
      rw [levelProjL2_levelDefect_of_lt
        (Finset.mem_range.1 (Finset.mem_filter.1 hr).1) f A (hres A)]
      rw [norm_neg]
    rw [hreal]
    exact ENNReal.ofReal_sum_of_nonneg (fun r _ => sq_nonneg _)
  have hsource_filter (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
      ∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2 =
        ∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
          ‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2 := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r hr
    by_cases he : Even (k + r)
    · simp [he]
    · have hparity : (Even k ∧ Odd r) ∨ (Odd k ∧ Even r) := by
        rcases Nat.even_or_odd k with hk | hk
        · rcases Nat.even_or_odd r with hr' | hr'
          · exact (he (Nat.even_add.2 ⟨fun _ => hr', fun _ => hk⟩)).elim
          · exact Or.inl ⟨hk, hr'⟩
        · rcases Nat.even_or_odd r with hr' | hr'
          · exact Or.inr ⟨hk, hr'⟩
          · have hke : ¬Even k := Nat.not_even_iff_odd.2 hk
            have hre : ¬Even r := Nat.not_even_iff_odd.2 hr'
            have hsum : Even (k + r) := Nat.even_add.2
              ⟨fun h => (hke h).elim, fun h => (hre h).elim⟩
            exact (he hsum).elim
      have hzero : levelProjL2 (n := m) r
          (mvL2 (restrictPoly A (levelTruncMv (n := n) k f))) = 0 :=
        levelProjL2_zero_restrictPoly_levelTruncMv_of_opposite_parity A f hparity
      simp [he, hzero]
  have hmeas_lower (k : ℕ) (hk : k ∈ K) :
      AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2)) ν := by
    let S : Finset ℕ := (Finset.range k).filter (fun r => Even (k + r))
    have hsource : AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ∑ r ∈ S, ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) ν := by
      apply Finset.aemeasurable_fun_sum S
      intro r hr
      rcases hrel k r (by simpa [S] using hr) with ⟨t, hkt⟩
      simpa [hkt] using
        (aemeasurable_levelProjL2_generic_even_frame
          (q := r) (t := t) hmn ν hν f)
    have hae : (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2)) =ᵐ[ν]
        (fun A : Matrix (Fin m) (Fin n) ℝ =>
          ∑ r ∈ S, ENNReal.ofReal
            (‖levelProjL2 (n := m) r
              (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) := by
      filter_upwards [] with A
      simpa [S] using hsource_eq k A
    exact hsource.congr hae.symm
  have hlower_meas : AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
      ∑ k ∈ K, ENNReal.ofReal
        (∑ r ∈ Finset.range k,
          ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2)) ν := by
    apply Finset.aemeasurable_fun_sum K
    intro k hk
    exact hmeas_lower k hk
  have hlower_point (k : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :
      (∑ r ∈ (Finset.range k).filter (fun r => Even (k + r)),
        ENNReal.ofReal
          (‖levelProjL2 (n := m) r
            (mvL2 (restrictPoly A (levelTruncMv (n := n) k f)))‖ ^ 2)) =
        ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) := by
    exact (hsource_eq k A).symm
  have hpoint (A : Matrix (Fin m) (Fin n) ℝ) :
      ∑ k ∈ K, levelDefectSq k f hres A =
        (∑ k ∈ K, ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2)) +
          (∑ k ∈ K, ENNReal.ofReal
            (∑ r ∈ Finset.range k,
              ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ) := by
    have hlevel (k : ℕ) :
        levelDefectSq k f hres A =
          ENNReal.ofReal
              (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) +
            ENNReal.ofReal
              (∑ r ∈ Finset.range k,
                ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) := by
      rw [levelDefectSq_eq_top_add_lower f hres A]
      rw [hsource_filter k A]
      rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => sq_nonneg _)]
      rw [hlower_point k A]
    calc
      ∑ k ∈ K, levelDefectSq k f hres A =
          ∑ k ∈ K,
            (ENNReal.ofReal
                (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) +
              ENNReal.ofReal
                (∑ r ∈ Finset.range k,
                  ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2)) := by
        apply Finset.sum_congr rfl
        intro k hk
        exact hlevel k
      _ = _ := by rw [Finset.sum_add_distrib]
  have hlower := lintegral_sum_lower_levelDefect_le_generic_nsq (d := d)
    hmn ν hν f hf hhom hres
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), levelDefectSq k f hres A ∂ν =
        ∫⁻ A, (∑ k ∈ K, ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2)) +
          (∑ k ∈ K, ENNReal.ofReal
            (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2)) ∂ν := by
      apply lintegral_congr
      intro A
      simpa [K, add_comm] using hpoint A
    _ = (∫⁻ A, ∑ k ∈ K, ENNReal.ofReal
          (∑ r ∈ Finset.range k,
            ‖levelProjL2 (n := m) r (levelDefect k f A (hres A))‖ ^ 2) ∂ν) +
        (∫⁻ A, ∑ k ∈ K, ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν) := by
      exact lintegral_add_left' hlower_meas _
    _ ≤ ENNReal.ofReal (genericTargetLowerTotalConst d * ‖hf.toLp f‖ ^ 2 /
          (n : ℝ) ^ 2) +
        (∫⁻ A, ∑ k ∈ K, ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν) := by
      gcongr
    _ = (∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν) +
        ENNReal.ofReal (genericTargetLowerTotalConst d * ‖hf.toLp f‖ ^ 2 /
        (n : ℝ) ^ 2) := by
      exact add_comm _ _

/-! ## Summing the top component over levels

The top square is the part of the split identified with the paper's `Q_k`.
The identity below is stated for the sum over `k ≤ d` and is the frame-side form of the per-level
top identity. -/

theorem lintegral_sum_top_levelDefectSq_eq_factorial_inv_mul_sphere
    {m n d : ℕ} (hmn : m + 1 = n)
    (ν : Measure (Matrix (Fin m) (Fin n) ℝ)) (hν : IsUniformFrameLaw ν)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (_root_.gaussianPi n))
    (hfmeas : Measurable f)
    (hres : ∀ A : Matrix (Fin m) (Fin n) ℝ,
      MemLp (restrictFun A f) 2 (_root_.gaussianPi m)) :
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
        (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
      ∑ k ∈ Finset.range (d + 1),
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) := by
  classical
  let K : Finset ℕ := Finset.range (d + 1)
  have htop_meas (k : ℕ) (hk : k ∈ K) :
      AEMeasurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2)) ν := by
    have hproj : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A))) :=
      (measurable_hsNormSqDefectOfProj (k := k) hfmeas).ennreal_ofReal.comp
        measurable_transpose_mul_self
    have hform : Measurable (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A))) :=
      measurable_const.mul hproj
    have hae : (fun A : Matrix (Fin m) (Fin n) ℝ =>
        ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2)) =ᵐ[ν]
        (fun A : Matrix (Fin m) (Fin n) ℝ =>
          ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
            ENNReal.ofReal (hsNormSqDefectOfProj k f (A.transpose * A))) := by
      filter_upwards [hν.coisometry] with A hA
      have hnorm := norm_sq_levelProjL2_levelDefect_eq_factorial_inv_sum
        (k := k) A hA f hf (hres A)
      have htop := top_level_sum_eq_hsNormSqDefectOfProj
        (k := k) A hA f (hres A)
      rw [hnorm, htop, ENNReal.ofReal_mul (by positivity)]
    exact hform.aemeasurable.congr hae.symm
  have hsplit :
      ∫⁻ A, ∑ k ∈ K, ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
        ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
          (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν :=
    lintegral_finsetSum' K (fun k hk => htop_meas k hk)
  calc
    ∫⁻ A, ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal
        (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν =
      ∑ k ∈ K, ∫⁻ A, ENNReal.ofReal
        (‖levelProjL2 (n := m) k (levelDefect k f A (hres A))‖ ^ 2) ∂ν := by
      simpa [K] using hsplit
    _ = ∑ k ∈ K, ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) := by
      apply Finset.sum_congr rfl
      intro k hk
      exact lintegral_top_levelDefectSq_eq_factorial_inv_mul_sphere
        hmn ν hν f hf hres
        ((measurable_hsNormSqDefectOfProj (k := k) hfmeas).ennreal_ofReal)
    _ = ∑ k ∈ Finset.range (d + 1), ENNReal.ofReal ((Nat.factorial k : ℝ)⁻¹) *
          ∫⁻ θ, ENNReal.ofReal (hsNormSqDefect k f θ) ∂(sphereLaw n) := by
      rfl

/-! ## The unrestricted `h₃` quadratic form

The last term in the paper's expansion of `Q_k` (Proposition 6.2.1) is obtained by expanding the
square of the full Gaussian barycenter.  It is kept separate from the two slab terms; the
identity below enters their combination `h₁ - 2 h₂ + h₃`. -/

theorem sum_sq_applyTensor_barycenter_eq_integral_prod {n k : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    ∑ I : Fin k → Fin n, (applyTensor M (barycenter k f) I) ^ 2 =
      ∫ x, ∫ y,
        (∑ I : Fin k → Fin n,
          applyTensor M (hermiteTensorEntry x) I *
            applyTensor M (hermiteTensorEntry y) I) * (f x * f y)
          ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  have hfint : ∀ α : Fin n → ℕ,
      Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) α x) (gaussianPi n) := by
    intro α
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi α)
  have hgi : ∀ I : Fin k → Fin n,
      Integrable (fun x => f x * applyTensor M (hermiteTensorEntry x) I)
        (gaussianPi n) := by
    intro I
    have hsum : Integrable
        (fun x => ∑ J : Fin k → Fin n,
          (f x * hermiteTensorEntry x J) *
            ∏ j : Fin k, M (J j) (I j)) (gaussianPi n) := by
      apply integrable_finsetSum
      intro J hJ
      simpa [hermiteTensorEntry, mul_assoc, mul_left_comm, mul_comm] using
        (hfint (multIdx J)).mul_const (∏ j : Fin k, M (J j) (I j))
    convert hsum using 1
    funext x
    simp only [applyTensor, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro J hJ
    ring
  have hsq : ∀ I : Fin k → Fin n,
      (applyTensor M (barycenter k f) I) ^ 2 =
        ∫ x, ∫ y,
          (applyTensor M (hermiteTensorEntry x) I *
            applyTensor M (hermiteTensorEntry y) I) * (f x * f y)
            ∂(gaussianPi n) ∂(gaussianPi n) := by
    intro I
    let g : (Fin n → ℝ) → ℝ :=
      fun x => f x * applyTensor M (hermiteTensorEntry x) I
    have hg : Integrable g (gaussianPi n) := by
      simpa [g] using hgi I
    have hprod : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        g z.1 * g z.2) ((gaussianPi n).prod (gaussianPi n)) :=
      hg.mul_prod hg
    calc
      (applyTensor M (barycenter k f) I) ^ 2 =
          (∫ x, g x ∂(gaussianPi n)) * (∫ x, g x ∂(gaussianPi n)) := by
            rw [applyTensor_barycenter_apply M f hfint I]
            change (∫ x, g x ∂(gaussianPi n)) ^ 2 =
              (∫ x, g x ∂(gaussianPi n)) * (∫ x, g x ∂(gaussianPi n))
            ring
      _ = ∫ z : (Fin n → ℝ) × (Fin n → ℝ), g z.1 * g z.2
            ∂((gaussianPi n).prod (gaussianPi n)) := by
            symm
            exact integral_prod_mul g g
      _ = ∫ x, ∫ y, g x * g y
            ∂(gaussianPi n) ∂(gaussianPi n) := by
            exact integral_prod _ hprod
      _ = ∫ x, ∫ y,
          (applyTensor M (hermiteTensorEntry x) I *
            applyTensor M (hermiteTensorEntry y) I) * (f x * f y)
            ∂(gaussianPi n) ∂(gaussianPi n) := by
            apply integral_congr_ae
            filter_upwards [] with x
            apply integral_congr_ae
            filter_upwards [] with y
            dsimp [g]
            ring
  calc
    ∑ I : Fin k → Fin n, (applyTensor M (barycenter k f) I) ^ 2 =
        ∑ I : Fin k → Fin n, ∫ x, ∫ y,
          (applyTensor M (hermiteTensorEntry x) I *
            applyTensor M (hermiteTensorEntry y) I) * (f x * f y)
            ∂(gaussianPi n) ∂(gaussianPi n) := by
      exact Finset.sum_congr rfl (fun I _ => hsq I)
    _ = ∫ x, ∑ I : Fin k → Fin n, ∫ y,
          (applyTensor M (hermiteTensorEntry x) I *
            applyTensor M (hermiteTensorEntry y) I) * (f x * f y)
            ∂(gaussianPi n) ∂(gaussianPi n) := by
      rw [← integral_finsetSum]
      intro I hI
      have hprodI : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          (f z.1 * applyTensor M (hermiteTensorEntry z.1) I) *
            (f z.2 * applyTensor M (hermiteTensorEntry z.2) I))
          ((gaussianPi n).prod (gaussianPi n)) := by
        exact (hgi I).mul_prod (hgi I)
      have hprodI' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          (applyTensor M (hermiteTensorEntry z.1) I *
            applyTensor M (hermiteTensorEntry z.2) I) * (f z.1 * f z.2))
          ((gaussianPi n).prod (gaussianPi n)) := by
        convert hprodI using 1
        funext z
        ring
      exact hprodI'.integral_prod_left
    _ = ∫ x, ∫ y, ∑ I : Fin k → Fin n,
          (applyTensor M (hermiteTensorEntry x) I *
            applyTensor M (hermiteTensorEntry y) I) * (f x * f y)
          ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.2 (fun I : Fin k → Fin n => by
        have hprodI : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
            (f z.1 * applyTensor M (hermiteTensorEntry z.1) I) *
              (f z.2 * applyTensor M (hermiteTensorEntry z.2) I))
            ((gaussianPi n).prod (gaussianPi n)) :=
          (hgi I).mul_prod (hgi I)
        have hprodI' : Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
            (applyTensor M (hermiteTensorEntry z.1) I *
              applyTensor M (hermiteTensorEntry z.2) I) * (f z.1 * f z.2))
            ((gaussianPi n).prod (gaussianPi n)) := by
          convert hprodI using 1
          funext z
          ring
        exact hprodI'.prod_right_ae)] with x hx
      rw [← integral_finsetSum]
      exact fun I hI => hx I
    _ = ∫ x, ∫ y,
        (∑ I : Fin k → Fin n,
          applyTensor M (hermiteTensorEntry x) I *
            applyTensor M (hermiteTensorEntry y) I) * (f x * f y)
          ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      rw [Finset.sum_mul]

/-! ## Integrated unrestricted `h₃` kernel

This is the sphere-integrated form of the preceding source-level identity.  It is the exact
unrestricted term of the paper's quadratic form `h₁ - 2 h₂ + h₃`. -/

theorem integral_sphere_sum_sq_applyTensor_barycenter_eq_projectedHermiteKernel
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n)) :
    ∫ θ, ∑ I : Fin k → Fin n,
        (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n) =
      ∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  let coeff : (Fin n → ℝ) → (Fin k → Fin n) → (Fin k → Fin n) →
      (Fin k → Fin n) → ℝ := fun θ I J L =>
    (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
      ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  let source : (Fin k → Fin n) → (Fin n → ℝ) → ℝ := fun J x =>
    f x * hermiteTensorEntry x J
  let T : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun θ x y =>
    (∑ I : Fin k → Fin n,
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) * (f x * f y)
  have hsource (J : Fin k → Fin n) :
      Integrable (source J) (gaussianPi n) := by
    dsimp [source]
    change Integrable (fun x => f x * Gaussian.hermiteMulti (n := n) (multIdx J) x)
      (gaussianPi n)
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi (multIdx J))
  have hcoef (I J L : Fin k → Fin n) :
      Integrable (fun θ => coeff θ I J L) (sphereLaw n) := by
    have hproj (a b : Fin n) :
        Measurable (fun θ : Fin n → ℝ => projPerpMatrix θ a b) :=
      (measurable_matrix_entry a b).comp measurable_projPerpMatrix
    have hmeas : Measurable (fun θ : Fin n → ℝ => coeff θ I J L) := by
      dsimp [coeff]
      exact (Finset.measurable_prod _ (fun r _ => hproj (J r) (I r))).mul
        (Finset.measurable_prod _ (fun r _ => hproj (L r) (I r)))
    refine integrable_of_ae_bound (C := (2 : ℝ) ^ (2 * k)) hmeas ?_
    have hentry (θ : Fin n → ℝ) (a b : Fin n) (hθ : ∀ i, |θ i| ≤ 1) :
        ‖projPerpMatrix θ a b‖ ≤ (2 : ℝ) := by
      rw [projPerpMatrix_apply]
      calc
        ‖(if a = b then (1 : ℝ) else 0) - θ a * θ b‖ ≤
            ‖(if a = b then (1 : ℝ) else 0)‖ + ‖θ a * θ b‖ :=
          norm_sub_le _ _
        _ ≤ 1 + (‖θ a‖ * ‖θ b‖) := by
          gcongr
          · by_cases hab : a = b <;> simp [hab]
          · rw [norm_mul]
        _ ≤ 1 + 1 * 1 := by
          gcongr
          · simpa [Real.norm_eq_abs] using hθ a
          · simpa [Real.norm_eq_abs] using hθ b
        _ = 2 := by norm_num
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hprod (K : Fin k → Fin n) :
        ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
            ∏ r : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
            (fun r hr => hentry θ (K r) (I r) hθ)
        _ = (2 : ℝ) ^ k := by simp
    dsimp [coeff]
    calc
      ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
          ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
          ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
            ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        gcongr
        · exact hprod J
        · exact hprod L
      _ = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have hterm1 (I J L : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L *
            (source L z.1.2 * source J z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hleft : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          coeff z.1 I J L * source L z.2)
        ((sphereLaw n).prod (gaussianPi n)) :=
      (hcoef I J L).mul_prod (hsource L)
    have hall := hleft.mul_prod (hsource J)
    convert hall using 1
    funext z
    ring
  have hterm2 (I J L : Fin k → Fin n) :
      Integrable
        (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          coeff z.2.2 I J L *
            (source L z.1 * source J z.2.1))
        ((gaussianPi n).prod ((gaussianPi n).prod (sphereLaw n))) := by
    have hright : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          source J z.1 * coeff z.2 I J L)
        ((gaussianPi n).prod (sphereLaw n)) :=
      (hsource J).mul_prod (hcoef I J L)
    have hall := (hsource L).mul_prod hright
    convert hall using 1
    funext z
    ring
  have hT1sum :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.1.1 I J L *
              (source L z.1.2 * source J z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    apply integrable_finsetSum
    intro I hI
    apply integrable_finsetSum
    intro J hJ
    apply integrable_finsetSum
    intro L hL
    exact hterm1 I J L
  have hT1 : Integrable
      (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        T z.1.1 z.1.2 z.2)
      (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    convert hT1sum using 1
    funext z
    dsimp [T, coeff, source]
    simp only [applyTensor, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    apply Finset.sum_congr rfl
    intro L hL
    ring
  have hT2sum :
      Integrable
        (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
          ∑ I : Fin k → Fin n, ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.2.2 I J L *
              (source L z.1 * source J z.2.1))
        ((gaussianPi n).prod ((gaussianPi n).prod (sphereLaw n))) := by
    apply integrable_finsetSum
    intro I hI
    apply integrable_finsetSum
    intro J hJ
    apply integrable_finsetSum
    intro L hL
    exact hterm2 I J L
  have hT2 : Integrable
      (fun z : (Fin n → ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        T z.2.2 z.1 z.2.1)
      ((gaussianPi n).prod ((gaussianPi n).prod (sphereLaw n))) := by
    convert hT2sum using 1
    funext z
    dsimp [T, coeff, source]
    simp only [applyTensor, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro I hI
    apply Finset.sum_congr rfl
    intro J hJ
    apply Finset.sum_congr rfl
    intro L hL
    ring
  have hpoint (θ : Fin n → ℝ) :
      ∑ I : Fin k → Fin n,
          (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2 =
        ∫ x, ∫ y, T θ x y ∂(gaussianPi n) ∂(gaussianPi n) := by
    simpa [T] using
      (sum_sq_applyTensor_barycenter_eq_integral_prod
        (M := projPerpMatrix θ) f hf)
  have hleft :
      ∫ θ, ∑ I : Fin k → Fin n,
          (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
          ∂(sphereLaw n) =
        ∫ θ, ∫ x, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(gaussianPi n) ∂(sphereLaw n) := by
    apply integral_congr_ae
    filter_upwards [] with θ
    exact hpoint θ
  have hHx : Integrable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫ y, T z.1 z.2 y ∂(gaussianPi n))
      ((sphereLaw n).prod (gaussianPi n)) :=
    hT1.integral_prod_left
  have hswap_outer :
      (∫ θ, ∫ x, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(gaussianPi n) ∂(sphereLaw n)) =
        ∫ x, ∫ θ, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(sphereLaw n) ∂(gaussianPi n) := by
    have huncurry : Integrable
        (Function.uncurry (fun θ x => ∫ y, T θ x y ∂(gaussianPi n)))
        ((sphereLaw n).prod (gaussianPi n)) := by
      change Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
        ∫ y, T z.1 z.2 y ∂(gaussianPi n))
        ((sphereLaw n).prod (gaussianPi n))
      exact hHx
    exact integral_integral_swap huncurry
  have hswap_inner : ∀ᵐ x ∂(gaussianPi n),
      (∫ θ, ∫ y, T θ x y ∂(gaussianPi n) ∂(sphereLaw n)) =
        ∫ y, ∫ θ, T θ x y ∂(sphereLaw n) ∂(gaussianPi n) := by
    filter_upwards [hT2.prod_right_ae] with x hx
    have hx' : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => T z.1 x z.2)
        ((sphereLaw n).prod (gaussianPi n)) := by
      have hswap := hx.swap
      simpa [Function.comp_def] using hswap
    exact integral_integral_swap hx'
  have hright :
      (∫ x, ∫ θ, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(sphereLaw n) ∂(gaussianPi n)) =
        ∫ x, ∫ y, ∫ θ, T θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
    apply integral_congr_ae
    exact hswap_inner
  have hkernel (x y : Fin n → ℝ) :
      ∫ θ, T θ x y ∂(sphereLaw n) =
        projectedHermiteKernel (k := k) x y * (f x * f y) := by
    dsimp [T, projectedHermiteKernel]
    rw [integral_mul_const]
  calc
    ∫ θ, ∑ I : Fin k → Fin n,
        (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n) =
        ∫ θ, ∫ x, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(gaussianPi n) ∂(sphereLaw n) := hleft
    _ = ∫ x, ∫ θ, ∫ y, T θ x y
          ∂(gaussianPi n) ∂(sphereLaw n) ∂(gaussianPi n) := hswap_outer
    _ = ∫ x, ∫ y, ∫ θ, T θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := hright
    _ = ∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
          ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      exact hkernel x y

/-! ## Finite-ε slab expansions

A Fubini step and the two finite-slab expansions give the signed quadratic form of
Proposition 6.2.1 at a fixed slab width `ε`, before the limit `ε → 0`. -/

lemma integral_sum_product_to_source_kernel
    {α β γ ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    [Fintype ι] {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    [SFinite μ] [SFinite ν] [SFinite ξ]
    (a : α → ι → β → ℝ) (b : α → ι → γ → ℝ)
    (h : ∀ i, Integrable
      (fun z : (α × β) × γ => a z.1.1 i z.1.2 * b z.1.1 i z.2)
      ((μ.prod ν).prod ξ)) :
    ∫ t, ∑ i : ι, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
      ∫ x, ∫ y, ∫ t, ∑ i : ι, a t i x * b t i y ∂μ ∂ξ ∂ν := by
  classical
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
  have he : MeasurePreserving e ((μ.prod ν).prod ξ) (μ.prod (ν.prod ξ)) :=
    measurePreserving_prodAssoc μ ν ξ
  have hassoc (i : ι) : Integrable
      (fun z : α × (β × γ) => a z.1 i z.2.1 * b z.1 i z.2.2)
      (μ.prod (ν.prod ξ)) := by
    apply (he.integrable_comp_emb e.measurableEmbedding).mp
    change Integrable
      (fun z : (α × β) × γ => a z.1.1 i z.1.2 * b z.1.1 i z.2)
      ((μ.prod ν).prod ξ)
    exact h i
  have hprodint (i : ι) :
      Integrable
        (fun t => (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ)) μ := by
    have hi := (hassoc i).integral_prod_left
    convert hi using 1
    funext t
    exact (integral_prod_mul (a t i) (b t i)).symm
  have hsingle (i : ι) :
      ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
        ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν := by
    have hfirst :
        ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
          ∫ t, ∫ z : β × γ, a t i z.1 * b t i z.2 ∂(ν.prod ξ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with t
      exact (integral_prod_mul (a t i) (b t i)).symm
    have hswap :
        (∫ t, ∫ z : β × γ, a t i z.1 * b t i z.2 ∂(ν.prod ξ) ∂μ) =
          ∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) :=
      integral_integral_swap (hassoc i)
    have hright :
        (∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν := by
      exact integral_prod _ (hassoc i).integral_prod_right
    exact hfirst.trans (hswap.trans hright)
  have hleft :
      ∫ t, ∑ i : ι, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
        ∑ i : ι, ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ := by
    simpa only [Finset.sum_apply] using
      (integral_finsetSum (μ := μ) (Finset.univ : Finset ι)
        (fun i hi => hprodint i))
  have hright :
      (∑ i : ι, ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν) =
        ∫ x, ∫ y, ∫ t, ∑ i : ι, a t i x * b t i y ∂μ ∂ξ ∂ν := by
    have hzi (i : ι) :
        Integrable
          (fun z : β × γ => ∫ t, a t i z.1 * b t i z.2 ∂μ)
          (ν.prod ξ) :=
      (hassoc i).integral_prod_right
    have hsumz :
        Integrable
          (fun z : β × γ => ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ)
          (ν.prod ξ) := by
      simpa only [Finset.sum_apply] using
        (integrable_finsetSum (μ := ν.prod ξ) (Finset.univ : Finset ι)
          (fun i hi => hzi i))
    have haei : ∀ i : ι, ∀ᵐ z : β × γ ∂(ν.prod ξ),
        Integrable (fun t => a t i z.1 * b t i z.2) μ :=
      fun i => (hassoc i).prod_left_ae
    have haeall : ∀ᵐ z : β × γ ∂(ν.prod ξ), ∀ i : ι,
        Integrable (fun t => a t i z.1 * b t i z.2) μ :=
      (ae_all_iff.mpr haei)
    have hsumz_integral :
        (∫ z : β × γ, ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∑ i : ι, ∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := by
      simpa only [Finset.sum_apply] using
        (integral_finsetSum (μ := ν.prod ξ) (Finset.univ : Finset ι)
          (fun i hi => hzi i))
    have hinner :
        (∫ z : β × γ, ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∫ z : β × γ, ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := by
      apply integral_congr_ae
      filter_upwards [haeall] with z hz
      exact (integral_finsetSum (μ := μ) (Finset.univ : Finset ι)
        (fun i hi => hz i)).symm
    have hsumz' : Integrable
        (fun z : β × γ => ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ)
        (ν.prod ξ) :=
      hsumz.congr (by
        filter_upwards [haeall] with z hz
        exact (integral_finsetSum (μ := μ) (Finset.univ : Finset ι)
          (fun i hi => hz i)).symm)
    have hprod :
        (∫ z : β × γ, ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ)) =
          ∫ x, ∫ y, ∫ t, ∑ i : ι, a t i x * b t i y ∂μ ∂ξ ∂ν :=
      integral_prod _ hsumz'
    calc
      (∑ i : ι, ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν) =
          ∑ i : ι, ∫ z : β × γ, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact (integral_prod _ (hzi i)).symm
      _ = ∫ z : β × γ, ∑ i : ι, ∫ t, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) :=
        hsumz_integral.symm
      _ = ∫ z : β × γ, ∫ t, ∑ i : ι, a t i z.1 * b t i z.2 ∂μ ∂(ν.prod ξ) := hinner
      _ = _ := hprod
  calc
    ∫ t, ∑ i : ι, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ =
        ∑ i : ι, ∫ t, (∫ x, a t i x ∂ν) * (∫ y, b t i y ∂ξ) ∂μ := hleft
    _ = ∑ i : ι, ∫ x, ∫ y, ∫ t, a t i x * b t i y ∂μ ∂ξ ∂ν := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hsingle i
    _ = _ := hright

/-- The one-slab term `h₂` at slab width `ε`: the sphere average of the product of the
slab-restricted and full projected Hermite barycenters equals the double Gaussian integral of
`f x f y` against the one-slab kernel. -/
theorem finite_epsilon_one_slab_quadratic_form
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    (Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n) =
      ∫ x, ∫ y, f x * f y *
        ((Real.sqrt (2 * Real.pi) / ε) *
          ∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n))
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  let coeff : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin k → Fin n) → (Fin k → Fin n) → ℝ :=
    fun θ I J L =>
      (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
        ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  let source : (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun J x => f x * hermiteTensorEntry x J
  let slabSource : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin n → ℝ) → ℝ :=
    fun θ J x => if |x ⬝ᵥ θ| ≤ ε then source J x else 0
  let a : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I x => if |x ⬝ᵥ θ| ≤ ε then
      f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I else 0
  let b : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I y => f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
  have hsource_int (J : Fin k → Fin n) :
      Integrable (source J) (gaussianPi n) := by
    dsimp [source]
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi (multIdx J))
  have hsource_meas (J : Fin k → Fin n) : Measurable (source J) := by
    dsimp [source]
    exact hfmeas.mul (measurable_hermiteTensorEntry J)
  have hdot_meas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 ⬝ᵥ z.1) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hslab_set : MeasurableSet
      {z : (Fin n → ℝ) × (Fin n → ℝ) | |z.2 ⬝ᵥ z.1| ≤ ε} := by
    exact measurableSet_le (measurable_abs.comp hdot_meas) measurable_const
  have hslab_meas (J : Fin k → Fin n) :
      Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2) := by
    dsimp [slabSource]
    exact Measurable.ite hslab_set (hsource_meas J |>.comp measurable_snd)
      measurable_const
  have hslab_int (J : Fin k → Fin n) :
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2)
        ((sphereLaw n).prod (gaussianPi n)) := by
    have hbase : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => source J z.2)
        ((sphereLaw n).prod (gaussianPi n)) :=
      (hsource_int J).comp_snd (sphereLaw n)
    apply hbase.mono (hslab_meas J).aestronglyMeasurable
    filter_upwards [] with z
    by_cases h : |z.2 ⬝ᵥ z.1| ≤ ε <;>
      simp [slabSource, h, Real.norm_eq_abs]
  have hproj_entry (θ : Fin n → ℝ) (a₁ b₁ : Fin n)
      (hθ : ∀ i, |θ i| ≤ 1) :
      ‖projPerpMatrix θ a₁ b₁‖ ≤ (2 : ℝ) := by
    rw [projPerpMatrix_apply]
    calc
      ‖(if a₁ = b₁ then (1 : ℝ) else 0) - θ a₁ * θ b₁‖ ≤
          ‖(if a₁ = b₁ then (1 : ℝ) else 0)‖ + ‖θ a₁ * θ b₁‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (‖θ a₁‖ * ‖θ b₁‖) := by
        gcongr
        · by_cases hab : a₁ = b₁ <;> simp [hab]
        · rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        · simpa [Real.norm_eq_abs] using hθ a₁
        · simpa [Real.norm_eq_abs] using hθ b₁
      _ = 2 := by norm_num
  have hcoeff_meas (I J L : Fin k → Fin n) :
      Measurable (fun θ : Fin n → ℝ => coeff θ I J L) := by
    dsimp [coeff]
    exact (Finset.measurable_prod _ (fun r _ =>
      (measurable_matrix_entry (J r) (I r)).comp measurable_projPerpMatrix)).mul
      (Finset.measurable_prod _ (fun r _ =>
        (measurable_matrix_entry (L r) (I r)).comp measurable_projPerpMatrix))
  have hcoeff_bound (I J L : Fin k → Fin n) :
      ∀ᵐ θ ∂(sphereLaw n), ‖coeff θ I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hprod (K : Fin k → Fin n) :
        ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
            ∏ r : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
            (fun r hr => hproj_entry θ (K r) (I r) hθ)
        _ = (2 : ℝ) ^ k := by simp
    dsimp [coeff]
    calc
      ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
          ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
          ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
            ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        gcongr
        · exact hprod J
        · exact hprod L
      _ = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have hcoeff_bound_prod (I J L : Fin k → Fin n) :
      ∀ᵐ z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)
        ∂(((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)),
        ‖coeff z.1.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    have hcoeff_bound_first :
        ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂((sphereLaw n).prod (gaussianPi n)),
          ‖coeff z.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
      apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
      · filter_upwards [hcoeff_bound I J L] with θ hθ
        exact Filter.Eventually.of_forall (fun z => hθ)
      · have h : Measurable
            (fun z : (Fin n → ℝ) × (Fin n → ℝ) => coeff z.1 I J L) :=
          (hcoeff_meas I J L).comp measurable_fst
        exact measurableSet_le h.norm measurable_const
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hcoeff_bound_first] with z hz
      exact Filter.Eventually.of_forall (fun y => hz)
    · have h : Measurable
          (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
            coeff z.1.1 I J L) :=
        (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
      exact measurableSet_le h.norm measurable_const
  have hterm (I J L : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L *
            (slabSource z.1.1 J z.1.2 * source L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hbase : Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          slabSource z.1.1 J z.1.2 * source L z.2)
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) :=
      (hslab_int J).mul_prod (hsource_int L)
    have hcoef3 : Measurable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L) :=
      (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
    exact hbase.bdd_mul hcoef3.aestronglyMeasurable (hcoeff_bound_prod I J L)
  have hglobal (I : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          a z.1.1 I z.1.2 * b z.1.1 I z.2)
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hsum : Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.1.1 I J L *
              (slabSource z.1.1 J z.1.2 * source L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
      simpa only [Finset.sum_apply] using
        (integrable_finsetSum
          (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
          (Finset.univ : Finset (Fin k → Fin n))
          (fun J hJ => by
            simpa only [Finset.sum_apply] using
              (integrable_finsetSum
                (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
                (Finset.univ : Finset (Fin k → Fin n))
                (fun L hL => hterm I J L))))
    convert hsum using 1
    funext z
    dsimp [a, b]
    by_cases hs : |z.1.2 ⬝ᵥ z.1.1| ≤ ε
    · simp [hs, slabSource, source, coeff, applyTensor]
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro J hJ
      apply Finset.sum_congr rfl
      intro L hL
      ring
    · simp [hs, slabSource]
  have hbase := integral_sum_product_to_source_kernel
    (μ := sphereLaw n) (ν := gaussianPi n) (ξ := gaussianPi n)
    (a := a) (b := b) hglobal
  let K : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun θ x y => if |x ⬝ᵥ θ| ≤ ε then
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
    else 0
  have hpoint (θ x y : Fin n → ℝ) :
      ∑ I : Fin k → Fin n, a θ I x * b θ I y =
        f x * f y * K θ x y := by
    dsimp [a, b, K]
    by_cases hs : |x ⬝ᵥ θ| ≤ ε
    · simp only [ite_eq_left hs]
      calc
        ∑ I : Fin k → Fin n,
            (f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) *
              (f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) =
            ∑ I : Fin k → Fin n,
              f x * f y *
                (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) := by
                apply Finset.sum_congr rfl
                intro I hI
                ring
        _ = f x * f y *
            ∑ I : Fin k → Fin n,
              applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I := by
                rw [Finset.mul_sum]
    · simp only [ite_eq_right hs]
      simp
  have hbase' :
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n) =
        ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
    calc
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n) =
          ∫ x, ∫ y, ∫ θ, ∑ I : Fin k → Fin n, a θ I x * b θ I y
            ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        simpa [a, b] using hbase
      _ = ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        apply integral_congr_ae
        filter_upwards [] with y
        apply integral_congr_ae
        filter_upwards [] with θ
        exact hpoint θ x y
  let c : ℝ := Real.sqrt (2 * Real.pi) / ε
  calc
    c *
          ∫ θ : Fin n → ℝ,
            ∑ I : Fin k → Fin n,
              (∫ x, if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
              else 0 ∂(gaussianPi n)) *
                (∫ y, f y * applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry y) I ∂(gaussianPi n))
            ∂(sphereLaw n) =
        c * (∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n)) :=
      congrArg (fun z => c * z) hbase'
    _ = ∫ x, c * (∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n)) ∂(gaussianPi n) := by
      exact (integral_const_mul c (fun x => ∫ y, ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n) ∂(gaussianPi n))).symm
    _ = ∫ x, ∫ y, c * (∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n)) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_const_mul c (fun y => ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n))).symm
    _ = ∫ x, ∫ y, c * (f x * f y * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      rw [integral_const_mul]
    _ = ∫ x, ∫ y, f x * f y * (c * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = _ := by
      simp [K, c]


/-- A bounded weight preserves integrability of a product dominated by two integrable factors. -/
lemma integrable_bounded_weighted_pair_prod
    {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} [IsFiniteMeasure μ] [SFinite ν]
    {F G : B → ℝ} (hF : Integrable F ν) (hG : Integrable G ν)
    {f g : A × B → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf_le : ∀ z, ‖f z‖ ≤ ‖F z.2‖) (hg_le : ∀ z, ‖g z‖ ≤ ‖G z.2‖)
    {c : (A × B) × B → ℝ} (hc : Measurable c) {C : ℝ}
    (hc_le : ∀ᵐ z ∂((μ.prod ν).prod ν), ‖c z‖ ≤ C) :
    Integrable (fun z => c z * (f z.1 * g (z.1.1, z.2))) ((μ.prod ν).prod ν) := by
  have h₁ : Measurable (fun z : (A × B) × B => f z.1) := hf.comp measurable_fst
  have hpair : Measurable (fun z : (A × B) × B => (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have h₂ : Measurable (fun z : (A × B) × B => g (z.1.1, z.2)) := hg.comp hpair
  have hprod : Integrable (fun z : (A × B) × B => f z.1 * g (z.1.1, z.2))
      ((μ.prod ν).prod ν) := by
    have hbase : Integrable (fun z : (A × B) × B => F z.1.2 * G z.2)
        ((μ.prod ν).prod ν) := (hF.comp_snd μ).mul_prod hG
    refine hbase.mono (h₁.mul h₂).aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_mul (hf_le z.1) (hg_le (z.1.1, z.2)) (norm_nonneg _) (norm_nonneg _)
  exact hprod.bdd_mul hc.aestronglyMeasurable hc_le

/-- The two-slab term `h₁` at slab width `ε`: the sphere average of the squared slab-restricted
projected Hermite barycenter equals the double Gaussian integral of `f x f y` against the
two-slab kernel. -/
theorem finite_epsilon_two_slab_quadratic_form
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) =
      ∫ x, ∫ y, f x * f y *
        ((Real.pi / (2 * ε ^ 2)) *
          ∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n))
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  classical
  let coeff : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin k → Fin n) → (Fin k → Fin n) → ℝ :=
    fun θ I J L =>
      (∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
        ∏ r : Fin k, projPerpMatrix θ (L r) (I r)
  let source : (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun J x => f x * hermiteTensorEntry x J
  let slabSource : (Fin n → ℝ) → (Fin k → Fin n) →
      (Fin n → ℝ) → ℝ :=
    fun θ J x => if |x ⬝ᵥ θ| ≤ ε then source J x else 0
  let a : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I x => if |x ⬝ᵥ θ| ≤ ε then
      f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I else 0
  let b : (Fin n → ℝ) → (Fin k → Fin n) → (Fin n → ℝ) → ℝ :=
    fun θ I y => if |y ⬝ᵥ θ| ≤ ε then
      f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I else 0
  have hsource_int (J : Fin k → Fin n) :
      Integrable (source J) (gaussianPi n) := by
    dsimp [source]
    exact hf.integrable_mul (hermiteMulti_memLp_two_gaussianPi (multIdx J))
  have hsource_meas (J : Fin k → Fin n) : Measurable (source J) := by
    dsimp [source]
    exact hfmeas.mul (measurable_hermiteTensorEntry J)
  have hdot_meas : Measurable
      (fun z : (Fin n → ℝ) × (Fin n → ℝ) => z.2 ⬝ᵥ z.1) := by
    unfold dotProduct
    apply Finset.measurable_sum
    intro i hi
    exact ((measurable_pi_apply i).comp measurable_snd).mul
      ((measurable_pi_apply i).comp measurable_fst)
  have hslab_set : MeasurableSet
      {z : (Fin n → ℝ) × (Fin n → ℝ) | |z.2 ⬝ᵥ z.1| ≤ ε} := by
    exact measurableSet_le (measurable_abs.comp hdot_meas) measurable_const
  have hslab_meas (J : Fin k → Fin n) :
      Measurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2) := by
    dsimp [slabSource]
    exact Measurable.ite hslab_set (hsource_meas J |>.comp measurable_snd)
      measurable_const
  have hslab_int (J : Fin k → Fin n) :
      Integrable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => slabSource z.1 J z.2)
        ((sphereLaw n).prod (gaussianPi n)) := by
    have hbase : Integrable
        (fun z : (Fin n → ℝ) × (Fin n → ℝ) => source J z.2)
        ((sphereLaw n).prod (gaussianPi n)) :=
      (hsource_int J).comp_snd (sphereLaw n)
    apply hbase.mono (hslab_meas J).aestronglyMeasurable
    filter_upwards [] with z
    by_cases h : |z.2 ⬝ᵥ z.1| ≤ ε <;>
      simp [slabSource, h, Real.norm_eq_abs]
  have hproj_entry (θ : Fin n → ℝ) (a₁ b₁ : Fin n)
      (hθ : ∀ i, |θ i| ≤ 1) :
      ‖projPerpMatrix θ a₁ b₁‖ ≤ (2 : ℝ) := by
    rw [projPerpMatrix_apply]
    calc
      ‖(if a₁ = b₁ then (1 : ℝ) else 0) - θ a₁ * θ b₁‖ ≤
          ‖(if a₁ = b₁ then (1 : ℝ) else 0)‖ + ‖θ a₁ * θ b₁‖ :=
        norm_sub_le _ _
      _ ≤ 1 + (‖θ a₁‖ * ‖θ b₁‖) := by
        gcongr
        · by_cases hab : a₁ = b₁ <;> simp [hab]
        · rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by
        gcongr
        · simpa [Real.norm_eq_abs] using hθ a₁
        · simpa [Real.norm_eq_abs] using hθ b₁
      _ = 2 := by norm_num
  have hcoeff_meas (I J L : Fin k → Fin n) :
      Measurable (fun θ : Fin n → ℝ => coeff θ I J L) := by
    dsimp [coeff]
    exact (Finset.measurable_prod _ (fun r _ =>
      (measurable_matrix_entry (J r) (I r)).comp measurable_projPerpMatrix)).mul
      (Finset.measurable_prod _ (fun r _ =>
        (measurable_matrix_entry (L r) (I r)).comp measurable_projPerpMatrix))
  have hcoeff_bound (I J L : Fin k → Fin n) :
      ∀ᵐ θ ∂(sphereLaw n), ‖coeff θ I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    filter_upwards [ae_abs_le_one_sphereLaw hn] with θ hθ
    have hprod (K : Fin k → Fin n) :
        ‖∏ r : Fin k, projPerpMatrix θ (K r) (I r)‖ ≤ (2 : ℝ) ^ k := by
      rw [norm_prod]
      calc
        ∏ r : Fin k, ‖projPerpMatrix θ (K r) (I r)‖ ≤
            ∏ r : Fin k, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun r hr => norm_nonneg _)
            (fun r hr => hproj_entry θ (K r) (I r) hθ)
        _ = (2 : ℝ) ^ k := by simp
    dsimp [coeff]
    calc
      ‖(∏ r : Fin k, projPerpMatrix θ (J r) (I r)) *
          ∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ =
          ‖∏ r : Fin k, projPerpMatrix θ (J r) (I r)‖ *
            ‖∏ r : Fin k, projPerpMatrix θ (L r) (I r)‖ := by rw [norm_mul]
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
        gcongr
        · exact hprod J
        · exact hprod L
      _ = (2 : ℝ) ^ (2 * k) := by
        rw [← pow_add]
        congr 1
        omega
  have hcoeff_bound_prod (I J L : Fin k → Fin n) :
      ∀ᵐ z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ)
        ∂(((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)),
        ‖coeff z.1.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
    have hcoeff_bound_first :
        ∀ᵐ z : (Fin n → ℝ) × (Fin n → ℝ) ∂((sphereLaw n).prod (gaussianPi n)),
          ‖coeff z.1 I J L‖ ≤ (2 : ℝ) ^ (2 * k) := by
      apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
      · filter_upwards [hcoeff_bound I J L] with θ hθ
        exact Filter.Eventually.of_forall (fun z => hθ)
      · have h : Measurable
            (fun z : (Fin n → ℝ) × (Fin n → ℝ) => coeff z.1 I J L) :=
          (hcoeff_meas I J L).comp measurable_fst
        exact measurableSet_le h.norm measurable_const
    apply (MeasureTheory.Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hcoeff_bound_first] with z hz
      exact Filter.Eventually.of_forall (fun y => hz)
    · have h : Measurable
          (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
            coeff z.1.1 I J L) :=
        (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
      exact measurableSet_le h.norm measurable_const
  have hterm (I J L : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          coeff z.1.1 I J L *
            (slabSource z.1.1 J z.1.2 * slabSource z.1.1 L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hslab_le (M : Fin k → Fin n) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
        ‖slabSource z.1 M z.2‖ ≤ ‖source M z.2‖ := by
      by_cases hz : |z.2 ⬝ᵥ z.1| ≤ ε
      · simp only [slabSource, hz, if_true, le_refl]
      · simpa only [slabSource, hz, if_false, norm_zero] using norm_nonneg (source M z.2)
    have hcoef3 : Measurable (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
        coeff z.1.1 I J L) :=
      (hcoeff_meas I J L).comp (measurable_fst.comp measurable_fst)
    exact integrable_bounded_weighted_pair_prod (hsource_int J) (hsource_int L)
      (hslab_meas J) (hslab_meas L) (hslab_le J) (hslab_le L)
      hcoef3 (hcoeff_bound_prod I J L)
  have hglobal (I : Fin k → Fin n) :
      Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          a z.1.1 I z.1.2 * b z.1.1 I z.2)
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
    have hsum : Integrable
        (fun z : ((Fin n → ℝ) × (Fin n → ℝ)) × (Fin n → ℝ) =>
          ∑ J : Fin k → Fin n, ∑ L : Fin k → Fin n,
            coeff z.1.1 I J L *
              (slabSource z.1.1 J z.1.2 * slabSource z.1.1 L z.2))
        (((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n)) := by
      simpa only [Finset.sum_apply] using
        (integrable_finsetSum
          (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
          (Finset.univ : Finset (Fin k → Fin n))
          (fun J hJ => by
            simpa only [Finset.sum_apply] using
              (integrable_finsetSum
                (μ := ((sphereLaw n).prod (gaussianPi n)).prod (gaussianPi n))
                (Finset.univ : Finset (Fin k → Fin n))
                (fun L hL => hterm I J L))))
    convert hsum using 1
    funext z
    dsimp [a, b]
    by_cases hsx : |z.1.2 ⬝ᵥ z.1.1| ≤ ε
    · by_cases hsy : |z.2 ⬝ᵥ z.1.1| ≤ ε
      · simp [hsx, hsy, slabSource, source, coeff, applyTensor]
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro J hJ
        apply Finset.sum_congr rfl
        intro L hL
        ring
      · simp [hsx, hsy, slabSource]
    · simp [hsx, slabSource]
  have hbase := integral_sum_product_to_source_kernel
    (μ := sphereLaw n) (ν := gaussianPi n) (ξ := gaussianPi n)
    (a := a) (b := b) hglobal
  let K : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ :=
    fun θ x y => if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
      ∑ I : Fin k → Fin n,
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
    else 0
  have hpoint (θ x y : Fin n → ℝ) :
      ∑ I : Fin k → Fin n, a θ I x * b θ I y =
        f x * f y * K θ x y := by
    dsimp [a, b, K]
    by_cases hsx : |x ⬝ᵥ θ| ≤ ε
    · by_cases hsy : |y ⬝ᵥ θ| ≤ ε
      · have hboth : |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε := ⟨hsx, hsy⟩
        simp only [ite_eq_left hsx, ite_eq_left hsy, ite_eq_left hboth]
        calc
          ∑ I : Fin k → Fin n,
              (f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I) *
                (f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) =
              ∑ I : Fin k → Fin n,
                f x * f y *
                  (applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                    applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I) := by
            apply Finset.sum_congr rfl
            intro I hI
            ring
          _ = f x * f y *
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I := by
            rw [Finset.mul_sum]
      · simp [hsx, hsy]
    · simp [hsx]
  have hbase' :
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) =
        ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
    calc
      ∫ θ, ∑ I : Fin k → Fin n,
          (∫ x, if |x ⬝ᵥ θ| ≤ ε then
            f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
          else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ)
                (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) =
          ∫ x, ∫ y, ∫ θ, ∑ I : Fin k → Fin n, a θ I x * b θ I y
            ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        simpa [a, b] using hbase
      _ = ∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n) := by
        apply integral_congr_ae
        filter_upwards [] with x
        apply integral_congr_ae
        filter_upwards [] with y
        apply integral_congr_ae
        filter_upwards [] with θ
        exact hpoint θ x y
  let c : ℝ := Real.pi / (2 * ε ^ 2)
  calc
    c *
          ∫ θ : Fin n → ℝ,
            ∑ I : Fin k → Fin n,
              (∫ x, if |x ⬝ᵥ θ| ≤ ε then
                f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
              else 0 ∂(gaussianPi n)) *
                (∫ y, if |y ⬝ᵥ θ| ≤ ε then
                  f y * applyTensor (projPerpMatrix θ)
                    (hermiteTensorEntry y) I
                else 0 ∂(gaussianPi n))
            ∂(sphereLaw n) =
        c * (∫ x, ∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n) ∂(gaussianPi n)) :=
      congrArg (fun z => c * z) hbase'
    _ = ∫ x, c * (∫ y, ∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n) ∂(gaussianPi n)) ∂(gaussianPi n) := by
      exact (integral_const_mul c (fun x => ∫ y, ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n) ∂(gaussianPi n))).symm
    _ = ∫ x, ∫ y, c * (∫ θ, f x * f y * K θ x y
          ∂(sphereLaw n)) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact (integral_const_mul c (fun y => ∫ θ, f x * f y * K θ x y
        ∂(sphereLaw n))).symm
    _ = ∫ x, ∫ y, c * (f x * f y * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      rw [integral_const_mul]
    _ = ∫ x, ∫ y, f x * f y * (c * (∫ θ, K θ x y
          ∂(sphereLaw n))) ∂(gaussianPi n) ∂(gaussianPi n) := by
      apply integral_congr_ae
      filter_upwards [] with x
      apply integral_congr_ae
      filter_upwards [] with y
      ring
    _ = _ := by
      simp [K, c]

/-! ## The three kernels at finite ε

This is the algebraic step following the two finite-slab expansions in Proposition 6.2.1.  The
three source quadratic forms are kept separate on the right-hand side; the estimate for arbitrary
sources identifies their joint kernel and takes the limit `ε → 0`. -/

/-- The finite-`ε` quadratic form `h₁ - 2 h₂ + h₃` of Proposition 6.2.1, written as the sum of
the two slab kernel forms and the unrestricted `h₃` kernel form. -/
theorem finite_epsilon_quadratic_form_eq_signed_kernel_forms
    {n k : ℕ} (hn : 0 < n)
    (f : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 (gaussianPi n))
    (hfmeas : Measurable f) (ε : ℝ) :
    (Real.pi / (2 * ε ^ 2)) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, if |y ⬝ᵥ θ| ≤ ε then
              f y * applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(gaussianPi n))
          ∂(sphereLaw n) -
      ((Real.sqrt (2 * Real.pi) / ε) *
        ∫ θ : Fin n → ℝ,
          ∑ I : Fin k → Fin n,
            (∫ x, if |x ⬝ᵥ θ| ≤ ε then
              f x * applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I
            else 0 ∂(gaussianPi n)) *
            (∫ y, f y * applyTensor (projPerpMatrix θ)
              (hermiteTensorEntry y) I ∂(gaussianPi n))
          ∂(sphereLaw n)) +
      ∫ θ : Fin n → ℝ,
        ∑ I : Fin k → Fin n,
          (applyTensor (projPerpMatrix θ) (barycenter k f) I) ^ 2
        ∂(sphereLaw n) =
      (∫ x, ∫ y, f x * f y *
        ((Real.pi / (2 * ε ^ 2)) *
          (∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n)))
        ∂(gaussianPi n) ∂(gaussianPi n)) -
      (∫ x, ∫ y, f x * f y *
        ((Real.sqrt (2 * Real.pi) / ε) *
          (∫ θ : Fin n → ℝ,
            if |x ⬝ᵥ θ| ≤ ε then
              ∑ I : Fin k → Fin n,
                applyTensor (projPerpMatrix θ) (hermiteTensorEntry x) I *
                  applyTensor (projPerpMatrix θ) (hermiteTensorEntry y) I
            else 0 ∂(sphereLaw n)))
        ∂(gaussianPi n) ∂(gaussianPi n)) +
      ∫ x, ∫ y, projectedHermiteKernel (k := k) x y * (f x * f y)
        ∂(gaussianPi n) ∂(gaussianPi n) := by
  have h1 := finite_epsilon_two_slab_quadratic_form (k := k) hn f hf hfmeas ε
  have h2 := finite_epsilon_one_slab_quadratic_form (k := k) hn f hf hfmeas ε
  have h3 := integral_sphere_sum_sq_applyTensor_barycenter_eq_projectedHermiteKernel (k := k) hn f hf
  rw [h1, h2, h3]



/-! ## Canonical slab limits

These are the pointwise limits of Proposition 6.2.3, for the kernel summed over the whole tensor
index and before any integration against the source; the dominated-convergence step for
arbitrary sources is separate. -/

lemma exists_projectedHermiteKernel_canonical_two_slab_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    ∃ Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) = normalizePi x ∧
        Q *ᵥ Gaussian.stdPair (normalizePi x ⬝ᵥ normalizePi y)
            (Fin.castSucc (Fin.last N)) (Fin.last (N + 1)) = normalizePi y ∧
        Filter.Tendsto
          (fun ε : ℝ =>
            (Real.pi / (2 * ε ^ 2)) *
              ∫ θ,
                (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then
                  ∑ I : Fin k → Fin (N + 2),
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) x) I *
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) y) I
                else 0) ∂(sphereLaw (N + 2)))
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
          (𝓝 (((N : ℝ) /
            (radialNorm x * radialNorm y *
              Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
            MvPolynomial.eval
              (canonicalCoordinates (radialNorm x)
                (radialNorm y * (normalizePi x ⬝ᵥ normalizePi y))
                (radialNorm y * Real.sqrt
                  (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2)))
              (canonicalH1Polynomial (N := N) (k := k)))) := by
  let axis : Fin (N + 2) := canonicalDoubleAxisIndex N
  let plane : Fin (N + 2) := canonicalDoublePlaneIndex N
  let ρ : ℝ := normalizePi x ⬝ᵥ normalizePi y
  let δ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have haxis_plane : axis ≠ plane := by
    simpa [axis, plane] using canonicalDoubleAxisIndex_ne_planeIndex N
  have hplane_axis : plane ≠ axis := haxis_plane.symm
  obtain ⟨Q, hQ, hQx, hQy, hlim⟩ :=
    exists_projectedHermiteKernel_two_slab_limit hN hx hy hxy
  have hρsq : ρ ^ 2 < 1 := by
    simpa [ρ] using hxy
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by linarith)
  have hax : 0 < radialNorm x := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have hay : 0 < radialNorm y := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hy)
  have haxis : canonicalAxisVector axis (radialNorm x) =
      radialNorm x • Pi.single axis (1 : ℝ) := by
    funext i
    by_cases hi : i = axis
    · subst i
      simp [canonicalAxisVector]
    · simp [canonicalAxisVector, hi]
  have hplane : canonicalPlaneVector axis plane (radialNorm y * ρ)
        (radialNorm y * δ) =
      radialNorm y • Gaussian.stdPair ρ axis plane := by
    funext i
    by_cases hi : i = axis
    · subst i
      simp [canonicalPlaneVector, Gaussian.stdPair, hplane_axis]
    · by_cases hi' : i = plane
      · subst i
        simp [canonicalPlaneVector, Gaussian.stdPair, δ, hi]
      · simp [canonicalPlaneVector, Gaussian.stdPair, hi, hi']
  have hxrad : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hyrad : radialNorm y • normalizePi y = y := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hy)), one_mul]
  have hcanonx : Q *ᵥ canonicalAxisVector axis (radialNorm x) = x := by
    have hQx' : Q *ᵥ Pi.single axis (1 : ℝ) = normalizePi x := by
      simpa [axis, canonicalDoubleAxisIndex] using hQx
    calc
      Q *ᵥ canonicalAxisVector axis (radialNorm x) =
          Q *ᵥ (radialNorm x • Pi.single axis (1 : ℝ)) := by rw [haxis]
      _ = radialNorm x • (Q *ᵥ Pi.single axis (1 : ℝ)) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm x • normalizePi x := by rw [hQx']
      _ = x := hxrad
  have hcanony : Q *ᵥ canonicalPlaneVector axis plane (radialNorm y * ρ)
        (radialNorm y * δ) = y := by
    calc
      Q *ᵥ canonicalPlaneVector axis plane (radialNorm y * ρ)
          (radialNorm y * δ) =
          Q *ᵥ (radialNorm y • Gaussian.stdPair ρ axis plane) := by
            rw [hplane]
      _ = radialNorm y • (Q *ᵥ Gaussian.stdPair ρ axis plane) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm y • normalizePi y := by
        have hQy' : Q *ᵥ Gaussian.stdPair ρ axis plane = normalizePi y := by
          simpa [ρ, axis, plane, canonicalDoubleAxisIndex,
            canonicalDoublePlaneIndex] using hQy
        rw [hQy']
      _ = y := hyrad
  have hcanonical :
      (∫ θ : Fin (N + 2) → ℝ,
        ∑ I : Fin k → Fin (N + 2),
          applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) y) I
        ∂(equatorialLaw2 N)) =
      MvPolynomial.eval
        (canonicalCoordinates (radialNorm x)
          (radialNorm y * ρ) (radialNorm y * δ))
        (canonicalH1Polynomial (N := N) (k := k)) := by
    have h := integral_projectedHermiteKernel_two_slab_frame_eq_canonicalH1Polynomial
      (N := N) (k := k) hN Q hQ (radialNorm x) (radialNorm y * ρ)
        (radialNorm y * δ)
    rw [hcanonx, hcanony] at h
    exact h
  rw [hcanonical] at hlim
  refine ⟨Q, hQ, ?_, ?_, ?_⟩
  · simpa [axis] using hQx
  · simpa [ρ, axis, plane] using hQy
  · simpa [ρ, δ] using hlim

lemma exists_projectedHermiteKernel_canonical_one_slab_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 1) → ℝ} (hx : x ≠ 0) :
    ∃ Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.last N) (1 : ℝ) = normalizePi x ∧
        Filter.Tendsto
          (fun ε : ℝ =>
            (Real.sqrt (2 * Real.pi) / ε) *
              ∫ θ,
                (if |x ⬝ᵥ θ| ≤ ε then
                  ∑ I : Fin k → Fin (N + 1),
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) x) I *
                    applyTensor (projPerpMatrix θ)
                      (hermiteTensorEntry (k := k) y) I
                else 0) ∂(sphereLaw (N + 1)))
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
          (𝓝 ((Real.sqrt (2 * Real.pi) / radialNorm x) *
            ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
              (∫ z, radialNorm z ∂(gaussianPi N)) *
                MvPolynomial.eval
                  (Q.transpose *ᵥ y)
                  (equatorialProjectedHermiteSectionPolynomial (k := k)
                    (Fin.last N)
                    (canonicalAxisVector (Fin.last N) (radialNorm x)))))) := by
  let l : Fin (N + 1) := Fin.last N
  let x₀ : Fin (N + 1) → ℝ := canonicalAxisVector l (radialNorm x)
  obtain ⟨Q, hQ, hQmap, hlim⟩ :=
    exists_projectedHermiteKernel_one_slab_limit hN hx
  have hQmap' : Q *ᵥ Pi.single l (1 : ℝ) = normalizePi x := by
    simpa [l] using hQmap
  have hax : 0 < radialNorm x := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have haxis : x₀ = radialNorm x • Pi.single l (1 : ℝ) := by
    funext i
    by_cases hi : i = l
    · subst i
      simp [x₀, canonicalAxisVector]
    · simp [x₀, canonicalAxisVector, hi]
  have hxrad : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, Pi.smul_apply, smul_eq_mul, normalizePi]
    rw [← mul_assoc, mul_inv_cancel₀
      (Real.sqrt_ne_zero'.2 (dotProduct_self_pos hx)), one_mul]
  have hx₀ : Q *ᵥ x₀ = x := by
    calc
      Q *ᵥ x₀ = Q *ᵥ (radialNorm x • Pi.single l (1 : ℝ)) := by rw [haxis]
      _ = radialNorm x • (Q *ᵥ Pi.single l (1 : ℝ)) := by
        rw [Matrix.mulVec_smul]
      _ = radialNorm x • normalizePi x := by rw [hQmap']
      _ = x := hxrad
  let z : Fin (N + 1) → ℝ := Q.transpose *ᵥ y
  have hQQt : Q * Q.transpose = 1 := by
    simpa [IsCoIsometry] using hQ
  have hz : Q *ᵥ z = y := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, hQQt]
    simp
  have hrot :
      (∫ θ : Fin (N + 1) → ℝ,
        ∑ I : Fin k → Fin (N + 1),
          applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) x) I *
            applyTensor (projPerpMatrix (Q *ᵥ θ))
              (hermiteTensorEntry (k := k) y) I
        ∂(equatorialLaw N l)) =
      MvPolynomial.eval z
        (equatorialProjectedHermiteSectionPolynomial (k := k) l x₀) := by
    calc
      (∫ θ : Fin (N + 1) → ℝ,
          ∑ I : Fin k → Fin (N + 1),
            applyTensor (projPerpMatrix (Q *ᵥ θ))
                (hermiteTensorEntry (k := k) x) I *
              applyTensor (projPerpMatrix (Q *ᵥ θ))
                (hermiteTensorEntry (k := k) y) I
          ∂(equatorialLaw N l)) =
          ∫ θ : Fin (N + 1) → ℝ,
            ∑ I : Fin k → Fin (N + 1),
              applyTensor (projPerpMatrix (Q *ᵥ θ))
                  (hermiteTensorEntry (k := k) (Q *ᵥ x₀)) I *
                applyTensor (projPerpMatrix (Q *ᵥ θ))
                  (hermiteTensorEntry (k := k) (Q *ᵥ z)) I
            ∂(equatorialLaw N l) := by rw [hx₀, hz]
      _ = ∫ θ : Fin (N + 1) → ℝ,
            ∑ I : Fin k → Fin (N + 1),
              applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) x₀) I *
                applyTensor (projPerpMatrix θ)
                  (hermiteTensorEntry (k := k) z) I
            ∂(equatorialLaw N l) :=
        integral_projectedHermiteKernel_integrand_mulVec_invariant
          (equatorialLaw N l) hQ x₀ z
      _ = MvPolynomial.eval z
          (equatorialProjectedHermiteSectionPolynomial (k := k) l x₀) :=
        (eval_equatorialProjectedHermiteSectionPolynomial hN l x₀ z).symm
  rw [hrot] at hlim
  refine ⟨Q, hQ, hQmap, ?_⟩
  simpa [z, l, x₀] using hlim

/-- The canonical polynomial factor is bounded on the sphere-supported coordinate range, so the
angular section of the codimension-two row kernel is integrable for a fixed source point. -/

lemma integrable_canonical_h1_angular_section
    {m k : ℕ} (hm : 2 ≤ m)
    {x : Fin (m + 1) → ℝ} (hx : x ≠ 0) :
    Integrable
      (fun θ : Fin (m + 1) → ℝ =>
        MvPolynomial.eval
            (canonicalCoordinates (radialNorm x)
              (normalizePi x ⬝ᵥ θ)
              (Real.sqrt (max (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0)))
            (canonicalH1Polynomial (N := m - 1) (k := k)) *
          (Real.sqrt (max (1 - (θ ⬝ᵥ normalizePi x) ^ 2) 0))⁻¹)
      (sphereLaw (m + 1)) := by
  let g : (Fin (m + 1) → ℝ) → ℝ :=
    fun θ =>
      MvPolynomial.eval
          (canonicalCoordinates (radialNorm x)
            (normalizePi x ⬝ᵥ θ)
            (Real.sqrt (max (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0)))
          (canonicalH1Polynomial (N := m - 1) (k := k))
  have hg : Measurable g := by
    dsimp [g]
    have hz : Measurable (fun θ : Fin (m + 1) → ℝ =>
        canonicalCoordinates (radialNorm x)
          (normalizePi x ⬝ᵥ θ)
          (Real.sqrt (max (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0))) := by
      apply Measurable.of_eval
      intro i
      by_cases h0 : i = (0 : Fin 3)
      · subst i
        simpa only [canonicalCoordinates_zero] using
          (measurable_const : Measurable
            (fun _θ : Fin (m + 1) → ℝ => radialNorm x))
      by_cases h1 : i = (1 : Fin 3)
      · subst i
        simpa only [canonicalCoordinates_one] using
          (by fun_prop : Measurable (fun θ : Fin (m + 1) → ℝ =>
            normalizePi x ⬝ᵥ θ))
      have h2 : i = (2 : Fin 3) := by
        apply Fin.ext
        have hi := i.isLt
        omega
      subst i
      simpa only [canonicalCoordinates_two] using
        (by fun_prop : Measurable (fun θ : Fin (m + 1) → ℝ =>
          Real.sqrt (max (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0)))
    exact (MvPolynomial.continuous_eval
      (canonicalH1Polynomial (N := m - 1) (k := k))).measurable.comp hz
  let B : ℝ := 1 + |radialNorm x|
  let K : Set (Fin 3 → ℝ) :=
    Set.univ.pi (fun _ : Fin 3 => Set.Icc (-B) B)
  have hK : IsCompact K := by
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hcont :
      ContinuousOn
        (fun z : Fin 3 → ℝ =>
          ‖MvPolynomial.eval z
            (canonicalH1Polynomial (N := m - 1) (k := k))‖) K := by
    exact (continuous_norm.comp (MvPolynomial.continuous_eval
      (canonicalH1Polynomial (N := m - 1) (k := k)))).continuousOn
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have ha : 0 ≤ radialNorm x := by
    exact Real.sqrt_nonneg _
  have hB1 : (1 : ℝ) ≤ B := by
    dsimp [B]
    linarith [abs_nonneg (radialNorm x)]
  have ha_lower : -B ≤ radialNorm x := by
    dsimp [B]
    nlinarith [abs_nonneg (radialNorm x)]
  have ha_upper : radialNorm x ≤ B := by
    dsimp [B]
    nlinarith [le_abs_self (radialNorm x)]
  have hu : normalizePi x ⬝ᵥ normalizePi x = 1 :=
    dotProduct_self_normalizePi hx
  have hgbound : ∀ᵐ θ ∂(sphereLaw (m + 1)), ‖g θ‖ ≤ C := by
    filter_upwards [ae_dotProduct_self_sphereLaw (n := m + 1) (by omega)] with θ hθ
    have hρsq :
        (normalizePi x ⬝ᵥ θ) ^ 2 ≤ 1 :=
      Gaussian.sq_dotProduct_le_one_of_unit hu hθ
    have hρ_lower : -(1 : ℝ) ≤ normalizePi x ⬝ᵥ θ := by
      nlinarith [sq_nonneg (normalizePi x ⬝ᵥ θ + 1)]
    have hρ_upper : normalizePi x ⬝ᵥ θ ≤ 1 := by
      nlinarith [sq_nonneg (normalizePi x ⬝ᵥ θ - 1)]
    have hρB_lower : -B ≤ normalizePi x ⬝ᵥ θ := by
      nlinarith
    have hρB_upper : normalizePi x ⬝ᵥ θ ≤ B := by
      nlinarith
    have hc : 0 ≤ Real.sqrt (max
        (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0) := by
      exact Real.sqrt_nonneg _
    have hmax : max (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0 ≤ 1 := by
      apply max_le
      · nlinarith [sq_nonneg (normalizePi x ⬝ᵥ θ)]
      · norm_num
    have hc_upper : Real.sqrt (max
        (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0) ≤ 1 := by
      have hsquare := Real.sq_sqrt (le_max_right (1 -
        (normalizePi x ⬝ᵥ θ) ^ 2) 0)
      nlinarith
    have hz :
        canonicalCoordinates (radialNorm x)
            (normalizePi x ⬝ᵥ θ)
            (Real.sqrt (max (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0)) ∈ K := by
      dsimp [K]
      simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
      intro i
      by_cases h0 : i = (0 : Fin 3)
      · subst i
        simpa only [canonicalCoordinates_zero, Set.mem_Icc] using
          (show radialNorm x ∈ Set.Icc (-B) B from ⟨ha_lower, ha_upper⟩)
      by_cases h1 : i = (1 : Fin 3)
      · subst i
        simpa only [canonicalCoordinates_one, Set.mem_Icc] using
          (show normalizePi x ⬝ᵥ θ ∈ Set.Icc (-B) B from
            ⟨hρB_lower, hρB_upper⟩)
      have h2 : i = (2 : Fin 3) := by
        apply Fin.ext
        have hi := i.isLt
        omega
      subst i
      simpa only [canonicalCoordinates_two, Set.mem_Icc] using
        (show Real.sqrt (max (1 - (normalizePi x ⬝ᵥ θ) ^ 2) 0) ∈
          Set.Icc (-B) B from ⟨by nlinarith, by nlinarith⟩)
    simpa only [g, norm_norm] using hC _ hz
  simpa only [g] using
    (integrable_bounded_mul_sphere_inv_sqrt_one_sub_dotProduct_sq
      hm hu hg hgbound)

/-! ## The second-moment statement of Theorem 6.1

`concentration_second_moment` in `UniqueGames.EldanMoshkovitz.ConcentrationFinal` states the
second-moment bound, and `concentration_degree_d` follows by Chebyshev after summing over levels.
The factor `‖f‖₂²` reflects the quadratic dependence on `f`.

The second moment is written as a **lower Lebesgue integral** (`∫⁻`, `ℝ≥0∞`-valued) rather than a
Bochner integral: a Bochner integral of a non-integrable function is `0` by convention, which
would make a `∫ … ≤ C…` statement vacuously true whenever integrability fails.  The `∫⁻` form
does not have this defect. -/

/-! ## Per-level concentration and the frame/sphere transport

`UniqueGames.EldanMoshkovitz.ConcentrationAnalytic` sums the level estimates for arbitrary
sources; `UniqueGames.EldanMoshkovitz.ConcentrationFinal` states
`exists_lintegral_sum_levelDefectSq_le` and `concentration_second_moment`. The constants depend
on the degree bound, but are chosen before the dimension, frame law, and function. Summing over
levels uses `(∑ a_k)² ≤ (d+1) ∑ a_k²`.

The tensor comparison concerns the top Hermite component. Restriction can
create lower intrinsic levels, so the full `levelDefect` norm cannot be
identified with the projected tensor defect.
`UniqueGames.EldanMoshkovitz.HermiteTensor.TopComponent` gives the top-component comparison and
factorial Parseval identity; lower-level leakage requires separate estimates. In particular,
`‖b_k(g)‖²_HS = k! · ‖g^{=k}‖²`, so the corresponding norm factor is `√(k!)`.
`UniqueGames.EldanMoshkovitz.HermiteTensor.CoIsometry` gives the rectangular co-isometry identity
`H^{(m,k)}(A x)[u] = H^{(n,k)}(x)[Aᵀ u]`.

The frame/sphere transport does not choose a sign. A frame determines its unit normal
only up to sign, and an arbitrary measurable sign choice need not be
orthogonally invariant. `map_transpose_mul_self_eq` expresses the required equality of
projection-matrix laws: `ν.map (fun A => Aᵀ A) = (sphereLaw n).map projPerpMatrix`.
The corresponding nonnegative-integral identity is
`lintegral_comp_transpose_mul_self`.

The sphere reduction distinguishes block diagonality from a scalar action on
each harmonic space: a self-adjoint operator preserving every polynomial
filtration space alone gives only block diagonality. The reproducing-kernel
identification is needed to express its quadratic form through projection
norms. The pointwise radial estimates and sphere fourth moments then provide
the `O_k(1/n²)` scale.
-/
end

end UniqueGames.EldanMoshkovitz
