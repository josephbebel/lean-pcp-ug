import Gaussian.Hermite.Expansion.Parseval
import Gaussian.Hermite.Multi.CorrelatedExpectation
open Finset

/-!
# Correlated Parseval / noise-stability formula for Hermite coefficients

This file proves the standard identity

`𝔼_ρ[g(X) g(Y)] = ∑' α, ρ^(multiDegree α) * (hermiteCoeff g α)^2`

for `g ∈ L²(γⁿ)` and `0 < ρ < 1`, where `(X,Y)` are `ρ`-correlated Gaussians coordinatewise.

We phrase it in terms of `gaussianExpectation` (the bivariate Gaussian integral) and the concrete
scalar coefficients `hermiteCoeff`.
-/

namespace Gaussian
namespace Hermite

open scoped BigOperators ENNReal InnerProductSpace
open BigOperators Real MeasureTheory ProbabilityTheory

noncomputable section

  variable {n : ℕ}

  local notation3 "μg" => (gaussianPi n)

  /-- The law of `n` independent `ρ`-correlated pairs: the product of `n` copies of
  `bivariateGaussian ρ` on `Fin n → ℝ × ℝ`. -/
  abbrev μbiv (ρ : ℝ) : Measure (Fin n → ℝ × ℝ) :=
    Measure.pi (fun _ : Fin n => bivariateGaussian ρ)

  /-- The first components `(xᵢ)ᵢ` of a vector of pairs. -/
  abbrev X (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).1
  /-- The second components `(yᵢ)ᵢ` of a vector of pairs. -/
  abbrev Y (xy : Fin n → ℝ × ℝ) : Fin n → ℝ := fun i => (xy i).2

  lemma measurable_X : Measurable (X (n := n)) :=
    Measurable.of_eval (fun i => measurable_fst.comp (measurable_pi_apply i))

  lemma measurable_Y : Measurable (Y (n := n)) :=
    Measurable.of_eval (fun i => measurable_snd.comp (measurable_pi_apply i))

  lemma measurePreserving_X (ρ : ℝ) :
      MeasurePreserving (X (n := n)) (μbiv (n := n) ρ) μg := by
    refine ⟨measurable_X (n := n), ?_⟩
    -- `pi_map_pi` distributes the map over coordinates, and the first marginal is standard Gaussian.
    change
        Measure.map (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).1)
            (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) =
          Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    rw [MeasureTheory.Measure.pi_map_pi (fun _ : Fin n => measurable_fst.aemeasurable)]
    congr 1
    funext _i
    rw [← MeasureTheory.Measure.fst]
    exact bivariateGaussian_fst_marginal ρ

  lemma measurePreserving_Y (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1) :
      MeasurePreserving (Y (n := n)) (μbiv (n := n) ρ) μg := by
    refine ⟨measurable_Y (n := n), ?_⟩
    -- `pi_map_pi` distributes the map over coordinates, and the second marginal is standard Gaussian.
    change
      Measure.map (fun xy : Fin n → ℝ × ℝ => fun i : Fin n => (xy i).2)
          (Measure.pi (fun _ : Fin n => bivariateGaussian ρ)) =
        Measure.pi (fun _ : Fin n => gaussianReal 0 1)
    rw [MeasureTheory.Measure.pi_map_pi (fun _ : Fin n => measurable_snd.aemeasurable)]
    congr 1
    funext _i
    rw [← MeasureTheory.Measure.snd]
    exact bivariateGaussian_snd_marginal ρ (by
      rw [abs_of_pos hρ.1]
      exact hρ.2.le)

  /-- For `f, g ∈ L²(γⁿ)` and `0 < ρ < 1`, `𝔼_ρ[f(X) g(Y)]` is the `L²(μbiv ρ)` inner product of
  `f ∘ X` and `g ∘ Y`. -/
  lemma gaussianExpectation_eq_inner_comp
      (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
      (f g : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) (hg : MemLp g 2 μg) :
      gaussianExpectation (n := n) ρ (fun x y => f x * g y) =
        (⟪MeasureTheory.Lp.compMeasurePreserving (X (n := n))
            (measurePreserving_X (n := n) ρ) (hf.toLp f),
          MeasureTheory.Lp.compMeasurePreserving (Y (n := n))
            (measurePreserving_Y (n := n) ρ hρ) (hg.toLp g)⟫_ℝ) := by
    classical
    unfold gaussianExpectation μbiv X Y
    set μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
    set fLp : (Fin n → ℝ) →₂[μg] ℝ := hf.toLp f
    set gLp : (Fin n → ℝ) →₂[μg] ℝ := hg.toLp g

    have hXmp : MeasurePreserving (X (n := n)) μ μg := by
      change MeasurePreserving (X (n := n)) (μbiv (n := n) ρ) μg
      exact measurePreserving_X (n := n) ρ
    have hYmp : MeasurePreserving (Y (n := n)) μ μg := by
      change MeasurePreserving (Y (n := n)) (μbiv (n := n) ρ) μg
      exact measurePreserving_Y (n := n) ρ hρ

    have h_fX :
        (MeasureTheory.Lp.compMeasurePreserving (X (n := n)) hXmp fLp) =ᵐ[μ]
          fun xy => f (X (n := n) xy) := by
      have h1 :
          (MeasureTheory.Lp.compMeasurePreserving (X (n := n)) hXmp fLp) =ᵐ[μ]
            (fun xy => fLp (X (n := n) xy)) :=
        MeasureTheory.Lp.coeFn_compMeasurePreserving fLp hXmp
      have h2 : (fun x => fLp x) =ᵐ[μg] f :=
        MeasureTheory.MemLp.coeFn_toLp hf
      have h2' :
          (fun xy => fLp (X (n := n) xy)) =ᵐ[μ] fun xy => f (X (n := n) xy) := by
        -- Pull back the a.e. equality along `X` using `μ.map X = μg`.
        have : ∀ᵐ xy ∂μ, (fun x => fLp x = f x) (X (n := n) xy) := by
          have h2μ : ∀ᵐ x ∂Measure.map (X (n := n)) μ, fLp x = f x := by
            rw [hXmp.map_eq]
            change (fun x => fLp x) =ᵐ[μg] f
            exact h2
          exact MeasureTheory.ae_of_ae_map hXmp.aemeasurable h2μ
        filter_upwards [this] with xy hxy
        exact hxy
      exact h1.trans h2'

    have h_gY :
        (MeasureTheory.Lp.compMeasurePreserving (Y (n := n)) hYmp gLp) =ᵐ[μ]
          fun xy => g (Y (n := n) xy) := by
      have h1 :
          (MeasureTheory.Lp.compMeasurePreserving (Y (n := n)) hYmp gLp) =ᵐ[μ]
            (fun xy => gLp (Y (n := n) xy)) :=
        MeasureTheory.Lp.coeFn_compMeasurePreserving gLp hYmp
      have h2 : (fun x => gLp x) =ᵐ[μg] g :=
        MeasureTheory.MemLp.coeFn_toLp hg
      have h2' :
          (fun xy => gLp (Y (n := n) xy)) =ᵐ[μ] fun xy => g (Y (n := n) xy) := by
        have : ∀ᵐ xy ∂μ, (fun x => gLp x = g x) (Y (n := n) xy) := by
          have h2μ : ∀ᵐ x ∂Measure.map (Y (n := n)) μ, gLp x = g x := by
            rw [hYmp.map_eq]
            change (fun x => gLp x) =ᵐ[μg] g
            exact h2
          exact MeasureTheory.ae_of_ae_map hYmp.aemeasurable h2μ
        filter_upwards [this] with xy hxy
        exact hxy
      exact h1.trans h2'

    -- Convert the inner product to an integral and rewrite the integrand using the a.e. reps.
    set fX : (Fin n → ℝ × ℝ) →₂[μ] ℝ :=
      MeasureTheory.Lp.compMeasurePreserving (X (n := n)) hXmp fLp
    set gY : (Fin n → ℝ × ℝ) →₂[μ] ℝ :=
      MeasureTheory.Lp.compMeasurePreserving (Y (n := n)) hYmp gLp
    change
      (∫ xy : Fin n → ℝ × ℝ, f (X (n := n) xy) * g (Y (n := n) xy) ∂μ) =
        ⟪fX, gY⟫_ℝ

    have hmul :
        (fun xy : Fin n → ℝ × ℝ => fX xy * gY xy) =ᵐ[μ]
          fun xy => f (X (n := n) xy) * g (Y (n := n) xy) := by
      filter_upwards [h_fX, h_gY] with xy hx hy
      have hx' : fX xy = f (X (n := n) xy) := by simpa [fX] using hx
      have hy' : gY xy = g (Y (n := n) xy) := by simpa [gY] using hy
      simp [hx', hy']

    have hinner :
        ⟪fX, gY⟫_ℝ = ∫ xy : Fin n → ℝ × ℝ, fX xy * gY xy ∂μ := by
      simp [MeasureTheory.L2.inner_def, mul_comm]
    have hintegral :
        (∫ xy : Fin n → ℝ × ℝ, f (X (n := n) xy) * g (Y (n := n) xy) ∂μ) =
          ∫ xy : Fin n → ℝ × ℝ, fX xy * gY xy ∂μ := by
      simpa using (MeasureTheory.integral_congr_ae hmul.symm)
    exact hintegral.trans hinner.symm

/-- Correlated Parseval (Mehler) identity, bilinear form: for `f, g ∈ L²(γⁿ)` and `0 < ρ < 1`,
`𝔼_ρ[f(X) g(Y)] = ∑' α, ρ^{|α|} f̂(α) ĝ(α)`, with `f̂(α) = hermiteCoeff f α`. -/
lemma correlatedParseval
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (f g : (Fin n → ℝ) → ℝ) (hf : MemLp f 2 μg) (hg : MemLp g 2 μg) :
    gaussianExpectation (n := n) ρ (fun x y => f x * g y) =
      ∑' α : Fin n → ℕ, (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) *
        (hermiteCoeff (n := n) g α) := by
  classical
  have hρ' : 0 ≤ ρ ∧ ρ ≤ 1 := ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩

  -- Work in `L²(γⁿ)` with the Hermite Hilbert basis built from `hermiteL2`.
  have h_dense : ⊤ ≤ (Submodule.span ℝ (Set.range (hermiteL2 (n := n)))).topologicalClosure := by
    have htop :
        (Submodule.span ℝ (Set.range (hermiteL2 (n := n)))).topologicalClosure = ⊤ :=
      hermiteL2_dense_span (n := n)
    rw [htop]

  let b :
      HilbertBasis (Fin n → ℕ) ℝ ((Fin n → ℝ) →₂[μg] ℝ) :=
    HilbertBasis.mk (hermiteL2_orthonormal (n := n)) h_dense

  have hb_apply (α : Fin n → ℕ) : b α = hermiteL2 (n := n) α := by
    simp [b]

  have hcoeff_f (α : Fin n → ℕ) :
      b.repr (hf.toLp f) α = hermiteCoeff (n := n) f α := by
    simp [HilbertBasis.repr_apply_apply, hb_apply, hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) f hf]

  have hcoeff_g (α : Fin n → ℕ) :
      b.repr (hg.toLp g) α = hermiteCoeff (n := n) g α := by
    simp [HilbertBasis.repr_apply_apply, hb_apply, hermiteCoeff_eq_inner_hermiteL2_toLp (n := n) g hg]

  -- Move to the correlated measure and express `gaussianExpectation` as an inner product there.
  have h_expect :
      gaussianExpectation (n := n) ρ (fun x y => f x * g y) =
        ⟪(MeasureTheory.Lp.compMeasurePreserving (X (n := n))
              (measurePreserving_X (n := n) ρ) (hf.toLp f)),
          (MeasureTheory.Lp.compMeasurePreserving (Y (n := n))
              (measurePreserving_Y (n := n) ρ hρ) (hg.toLp g))⟫_ℝ :=
    gaussianExpectation_eq_inner_comp (n := n) ρ hρ f g hf hg

  -- The correlated inner product of basis vectors is diagonal with eigenvalue `ρ^{|α|}`.
  have h_basis_corr (α β : Fin n → ℕ) :
      ⟪(MeasureTheory.Lp.compMeasurePreserving (X (n := n))
            (measurePreserving_X (n := n) ρ) (b α)),
        (MeasureTheory.Lp.compMeasurePreserving (Y (n := n))
            (measurePreserving_Y (n := n) ρ hρ) (b β))⟫_ℝ =
        if α = β then ρ ^ (multiDegree α) else 0 := by
    -- Reduce to the already-proved formula for `hermiteNormalizedMulti`.
    have hXmp := measurePreserving_X (n := n) ρ
    have hYmp := measurePreserving_Y (n := n) ρ hρ
    have hbα : b α = hermiteL2 (n := n) α := hb_apply α
    have hbβ : b β = hermiteL2 (n := n) β := hb_apply β
    have hHα :
        (hermiteL2 (n := n) α : (Fin n → ℝ) → ℝ) =ᵐ[μg]
          hermiteNormalizedMulti (n := n) α :=
      MeasureTheory.MemLp.coeFn_toLp (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) α)
    have hHβ :
        (hermiteL2 (n := n) β : (Fin n → ℝ) → ℝ) =ᵐ[μg]
          hermiteNormalizedMulti (n := n) β :=
      MeasureTheory.MemLp.coeFn_toLp (hermiteNormalizedMulti_memLp_two_gaussianPi (n := n) β)
    have htmp :
        gaussianExpectation (n := n) ρ (fun x y =>
            (hermiteL2 (n := n) α x) * (hermiteL2 (n := n) β y)) =
          ⟪(MeasureTheory.Lp.compMeasurePreserving (X (n := n)) hXmp (hermiteL2 (n := n) α)),
            (MeasureTheory.Lp.compMeasurePreserving (Y (n := n)) hYmp (hermiteL2 (n := n) β))⟫_ℝ := by
      have hα_mem : MemLp (fun x : Fin n → ℝ => hermiteL2 (n := n) α x) 2 μg := by
        simpa using (MeasureTheory.Lp.memLp (hermiteL2 (n := n) α))
      have hβ_mem : MemLp (fun x : Fin n → ℝ => hermiteL2 (n := n) β x) 2 μg := by
        simpa using (MeasureTheory.Lp.memLp (hermiteL2 (n := n) β))
      simpa using (gaussianExpectation_eq_inner_comp (n := n) ρ hρ
        (fun x : Fin n → ℝ => hermiteL2 (n := n) α x)
        (fun x : Fin n → ℝ => hermiteL2 (n := n) β x) hα_mem hβ_mem)
    have h_exp :
        gaussianExpectation (n := n) ρ (fun x y =>
            (hermiteL2 (n := n) α x) * (hermiteL2 (n := n) β y)) =
          gaussianExpectation (n := n) ρ (fun x y =>
            hermiteNormalizedMulti (n := n) α x * hermiteNormalizedMulti (n := n) β y) := by
      -- Since `gaussianExpectation` integrates over `μbiv`, rewrite the a.e. equality along both marginals.
      unfold gaussianExpectation
      set μ : Measure (Fin n → ℝ × ℝ) := Measure.pi (fun _ : Fin n => bivariateGaussian ρ)
      have hXmp' : MeasurePreserving (X (n := n)) μ μg := by
        change MeasurePreserving (X (n := n)) (μbiv (n := n) ρ) μg
        exact hXmp
      have hYmp' : MeasurePreserving (Y (n := n)) μ μg := by
        change MeasurePreserving (Y (n := n)) (μbiv (n := n) ρ) μg
        exact hYmp
      have hα_pull :
          (fun xy : Fin n → ℝ × ℝ => hermiteL2 (n := n) α (X (n := n) xy)) =ᵐ[μ]
            fun xy => hermiteNormalizedMulti (n := n) α (X (n := n) xy) := by
        have : ∀ᵐ xy ∂μ, (fun x => hermiteL2 (n := n) α x = hermiteNormalizedMulti (n := n) α x)
            (X (n := n) xy) := by
          have hμmap : ∀ᵐ x ∂Measure.map (X (n := n)) μ,
              hermiteL2 (n := n) α x = hermiteNormalizedMulti (n := n) α x := by
            rw [hXmp'.map_eq]
            change ↑↑(hermiteL2 (n := n) α) =ᵐ[μg] hermiteNormalizedMulti (n := n) α
            exact hHα
          exact MeasureTheory.ae_of_ae_map hXmp'.aemeasurable hμmap
        filter_upwards [this] with xy hxy
        exact hxy
      have hβ_pull :
          (fun xy : Fin n → ℝ × ℝ => hermiteL2 (n := n) β (Y (n := n) xy)) =ᵐ[μ]
            fun xy => hermiteNormalizedMulti (n := n) β (Y (n := n) xy) := by
        have : ∀ᵐ xy ∂μ, (fun x => hermiteL2 (n := n) β x = hermiteNormalizedMulti (n := n) β x)
            (Y (n := n) xy) := by
          have hμmap : ∀ᵐ x ∂Measure.map (Y (n := n)) μ,
              hermiteL2 (n := n) β x = hermiteNormalizedMulti (n := n) β x := by
            rw [hYmp'.map_eq]
            change ↑↑(hermiteL2 (n := n) β) =ᵐ[μg] hermiteNormalizedMulti (n := n) β
            exact hHβ
          exact MeasureTheory.ae_of_ae_map hYmp'.aemeasurable hμmap
        filter_upwards [this] with xy hxy
        exact hxy
      have hmul :
          (fun xy : Fin n → ℝ × ℝ =>
              (hermiteL2 (n := n) α (X (n := n) xy)) *
                (hermiteL2 (n := n) β (Y (n := n) xy))) =ᵐ[μ]
            fun xy =>
              hermiteNormalizedMulti (n := n) α (X (n := n) xy) *
                hermiteNormalizedMulti (n := n) β (Y (n := n) xy) := by
        filter_upwards [hα_pull, hβ_pull] with xy hx hy
        simp [hx, hy]
      change
        (∫ xy : Fin n → ℝ × ℝ,
          hermiteL2 (n := n) α (X (n := n) xy) *
            hermiteL2 (n := n) β (Y (n := n) xy) ∂μ) =
        ∫ xy : Fin n → ℝ × ℝ,
          hermiteNormalizedMulti (n := n) α (X (n := n) xy) *
            hermiteNormalizedMulti (n := n) β (Y (n := n) xy) ∂μ
      exact MeasureTheory.integral_congr_ae hmul
    have hcorr := correlatedExpectation_hermiteNormalizedMulti (n := n) α β ρ hρ'
    have : ⟪(MeasureTheory.Lp.compMeasurePreserving (X (n := n)) hXmp (hermiteL2 (n := n) α)),
              (MeasureTheory.Lp.compMeasurePreserving (Y (n := n)) hYmp (hermiteL2 (n := n) β))⟫_ℝ =
            if α = β then ρ ^ multiDegree α else 0 := by
      have : gaussianExpectation (n := n) ρ (fun x y =>
            (hermiteL2 (n := n) α x) * (hermiteL2 (n := n) β y)) =
          if α = β then ρ ^ multiDegree α else 0 := by
        simpa [h_exp] using hcorr
      simpa [htmp] using this
    simpa [hbα, hbβ] using this

  -- Define the continuous linear maps taking `L²(μg)` to `L²(μbiv)` by composition.
  let compX :
      ((Fin n → ℝ) →₂[μg] ℝ) →ₗᵢ[ℝ] ((Fin n → ℝ × ℝ) →₂[μbiv (n := n) ρ] ℝ) :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
      (X (n := n)) (measurePreserving_X (n := n) ρ)
  let compY :
      ((Fin n → ℝ) →₂[μg] ℝ) →ₗᵢ[ℝ] ((Fin n → ℝ × ℝ) →₂[μbiv (n := n) ρ] ℝ) :=
    MeasureTheory.Lp.compMeasurePreservingₗᵢ (𝕜 := ℝ) (p := (2 : ℝ≥0∞))
      (Y (n := n)) (measurePreserving_Y (n := n) ρ hρ)

  have h_expect' :
      gaussianExpectation (n := n) ρ (fun x y => f x * g y) =
        ⟪compX (hf.toLp f), compY (hg.toLp g)⟫_ℝ := by
    exact h_expect

  -- Consider the net of finite partial sums in the Hilbert basis expansion.
  let Fs : Finset (Fin n → ℕ) → ((Fin n → ℝ) →₂[μg] ℝ) :=
    fun s => Finset.sum s (fun α => (b.repr (hf.toLp f) α) • (b α))
  let Gs : Finset (Fin n → ℕ) → ((Fin n → ℝ) →₂[μg] ℝ) :=
    fun s => Finset.sum s (fun α => (b.repr (hg.toLp g) α) • (b α))

  have hFs_tendsto :
      Filter.Tendsto Fs Filter.atTop (nhds (hf.toLp f)) := by
    change HasSum (fun α => (b.repr (hf.toLp f) α) • b α) (hf.toLp f)
    exact b.hasSum_repr (hf.toLp f)

  have hGs_tendsto :
      Filter.Tendsto Gs Filter.atTop (nhds (hg.toLp g)) := by
    change HasSum (fun α => (b.repr (hg.toLp g) α) • b α) (hg.toLp g)
    exact b.hasSum_repr (hg.toLp g)

  have hFX_tendsto :
      Filter.Tendsto (fun s => compX (Fs s)) Filter.atTop (nhds (compX (hf.toLp f))) :=
    (compX.continuous.tendsto (hf.toLp f)).comp hFs_tendsto

  have hGY_tendsto :
      Filter.Tendsto (fun s => compY (Gs s)) Filter.atTop (nhds (compY (hg.toLp g))) :=
    (compY.continuous.tendsto (hg.toLp g)).comp hGs_tendsto

  -- The finite partial-sum identity.
  have h_finset (s : Finset (Fin n → ℕ)) :
      ⟪compX (Fs s), compY (Gs s)⟫_ℝ =
        ∑ α ∈ s, (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) *
          (hermiteCoeff (n := n) g α) := by
    classical
    have h_basis_corr' (α β : Fin n → ℕ) :
        ⟪compX (b α), compY (b β)⟫_ℝ =
          if α = β then ρ ^ multiDegree α else 0 := by
      exact h_basis_corr α β
    simp [Fs, Gs, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      hcoeff_f, hcoeff_g, h_basis_corr', mul_left_comm, mul_comm]

  -- The right-hand side is summable (Cauchy–Schwarz on `ℓ²` coefficients, with `|ρ^k| ≤ 1`).
  have h_summable :
      Summable (fun α : Fin n → ℕ =>
        (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) *
          (hermiteCoeff (n := n) g α)) := by
    have h_sq_f :
        Summable (fun α : Fin n → ℕ => (hermiteCoeff (n := n) f α) ^ 2) := by
      have hs :
          Summable (fun α : Fin n → ℕ => (⟪b α, hf.toLp f⟫_ℝ) ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (Orthonormal.inner_products_summable (𝕜 := ℝ) (v := (fun α => b α)) (x := hf.toLp f)
            b.orthonormal)
      have hfun :
          (fun α : Fin n → ℕ => (⟪b α, hf.toLp f⟫_ℝ) ^ 2) =
            fun α : Fin n → ℕ => (hermiteCoeff (n := n) f α) ^ 2 := by
        funext α
        have hα : ⟪b α, hf.toLp f⟫_ℝ = hermiteCoeff (n := n) f α := by
          simpa [HilbertBasis.repr_apply_apply] using (hcoeff_f α)
        simp [hα]
      simpa [hfun] using hs
    have h_sq_g :
        Summable (fun α : Fin n → ℕ => (hermiteCoeff (n := n) g α) ^ 2) := by
      have hs :
          Summable (fun α : Fin n → ℕ => (⟪b α, hg.toLp g⟫_ℝ) ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (Orthonormal.inner_products_summable (𝕜 := ℝ) (v := (fun α => b α)) (x := hg.toLp g)
            b.orthonormal)
      have hfun :
          (fun α : Fin n → ℕ => (⟪b α, hg.toLp g⟫_ℝ) ^ 2) =
            fun α : Fin n → ℕ => (hermiteCoeff (n := n) g α) ^ 2 := by
        funext α
        have hα : ⟪b α, hg.toLp g⟫_ℝ = hermiteCoeff (n := n) g α := by
          simpa [HilbertBasis.repr_apply_apply] using (hcoeff_g α)
        simp [hα]
      simpa [hfun] using hs
    have h_bound_summ :
        Summable (fun α : Fin n → ℕ =>
          (1 / 2 : ℝ) * ((hermiteCoeff (n := n) f α) ^ 2 + (hermiteCoeff (n := n) g α) ^ 2)) := by
      simpa [mul_add, add_mul] using (h_sq_f.add h_sq_g).mul_left (1 / 2 : ℝ)
    refine h_bound_summ.of_norm_bounded ?_
    intro α
    have hρpow : |ρ ^ (multiDegree α)| ≤ 1 := by
      have hρ0 : 0 ≤ ρ := le_of_lt hρ.1
      have hρ1 : ρ ≤ 1 := le_of_lt hρ.2
      simpa [abs_of_nonneg (pow_nonneg hρ0 _)] using (pow_le_one₀ (n := multiDegree α) hρ0 hρ1)
    -- First use `|ρ^k| ≤ 1` to remove the damping factor.
    have hρpow' : ‖ρ ^ (multiDegree α)‖ ≤ 1 := by
      simpa [Real.norm_eq_abs] using hρpow
    have hab :
        |hermiteCoeff (n := n) f α| * |hermiteCoeff (n := n) g α| ≤
          (1 / 2 : ℝ) * ((hermiteCoeff (n := n) f α) ^ 2 + (hermiteCoeff (n := n) g α) ^ 2) := by
      have h := two_mul_le_add_sq (|hermiteCoeff (n := n) f α|) (|hermiteCoeff (n := n) g α|)
      simpa [sq_abs] using (by nlinarith : (|hermiteCoeff (n := n) f α|) * (|hermiteCoeff (n := n) g α|)
        ≤ (1 / 2 : ℝ) * (|hermiteCoeff (n := n) f α| ^ 2 + |hermiteCoeff (n := n) g α| ^ 2))
    have hnab :
        0 ≤ |hermiteCoeff (n := n) f α| * |hermiteCoeff (n := n) g α| :=
      mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc
      ‖(ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) * hermiteCoeff (n := n) g α‖
          = ‖ρ ^ (multiDegree α)‖ * (|hermiteCoeff (n := n) f α| * |hermiteCoeff (n := n) g α|) := by
            simp [mul_assoc, mul_left_comm, mul_comm, Real.norm_eq_abs]
      _ ≤ 1 * (|hermiteCoeff (n := n) f α| * |hermiteCoeff (n := n) g α|) := by
            exact mul_le_mul_of_nonneg_right hρpow' hnab
      _ ≤ (1 / 2 : ℝ) * ((hermiteCoeff (n := n) f α) ^ 2 + (hermiteCoeff (n := n) g α) ^ 2) := by
            simpa using hab

  -- Take limits on the identity for partial sums.
  have h_tendsto_inner :
      Filter.Tendsto (fun s => ⟪compX (Fs s), compY (Gs s)⟫_ℝ) Filter.atTop
        (nhds ⟪compX (hf.toLp f), compY (hg.toLp g)⟫_ℝ) :=
    Filter.Tendsto.inner hFX_tendsto hGY_tendsto

  have h_tendsto_tsum :
      Filter.Tendsto (fun s : Finset (Fin n → ℕ) =>
          Finset.sum s (fun α => (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) *
            (hermiteCoeff (n := n) g α)))
        Filter.atTop
        (nhds (∑' α : Fin n → ℕ, (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) *
            (hermiteCoeff (n := n) g α))) := by
    simpa [HasSum] using (h_summable.hasSum)

  have h_tendsto_rhs :
      Filter.Tendsto (fun s => ⟪compX (Fs s), compY (Gs s)⟫_ℝ) Filter.atTop
        (nhds (∑' α : Fin n → ℕ, (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) *
            (hermiteCoeff (n := n) g α))) := by
    simpa [h_finset] using h_tendsto_tsum

  -- Conclude by uniqueness of limits.
  have :
      ⟪compX (hf.toLp f), compY (hg.toLp g)⟫_ℝ =
        ∑' α : Fin n → ℕ, (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) f α) *
          (hermiteCoeff (n := n) g α) :=
    tendsto_nhds_unique h_tendsto_inner h_tendsto_rhs

  simpa [h_expect'] using this

/-- Correlated Parseval (Mehler) identity for `f = g`:
`𝔼_ρ[g(X) g(Y)] = ∑' α, ρ^{|α|} ĝ(α)²`. -/
lemma correlatedParseval_coeff
    (ρ : ℝ) (hρ : 0 < ρ ∧ ρ < 1)
    (g : (Fin n → ℝ) → ℝ) (hg : MemLp g 2 μg) :
    gaussianExpectation (n := n) ρ (fun x y => g x * g y) =
      ∑' α : Fin n → ℕ, (ρ ^ (multiDegree α)) * (hermiteCoeff (n := n) g α) ^ 2 := by
  simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using
    (correlatedParseval (n := n) ρ hρ g g hg hg)

end
end Hermite
end Gaussian
