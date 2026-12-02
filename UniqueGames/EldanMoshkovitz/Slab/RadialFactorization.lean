import UniqueGames.EldanMoshkovitz.Frame.SphereBridge

/-!
# Radial factorization for the Gaussian direction

The coordinate one-slab calculation is carried out after writing the uniform law on the sphere
as the normalization of a Gaussian vector.  Its limit contains the Euclidean radius of the
Gaussian vector as a weight.  This file proves the polar factorization
`𝔼_γ [G(y/|y|) R(y)] = 𝔼_γ R · 𝔼_σ G` for rotation-invariant weights `R` (powers of the radius in
particular), and its two-source version, which turn such weighted direction integrals back into
integrals against `sphereLaw`.

The proof averages over the orthogonal group with Haar measure.  Rotation invariance of the
Gaussian and equivariance of `normalizePi` make the weighted integral invariant under every
rotation, while the Haar average is constant on the unit sphere.  No conditional measure or
polar-coordinate formula is used.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix

noncomputable section

/-- The Euclidean norm `|y| = √⟨y, y⟩` of a coordinate vector, the radius used by `normalizePi`. -/
def radialNorm {N : ℕ} (y : Fin N → ℝ) : ℝ :=
  Real.sqrt (y ⬝ᵥ y)

lemma measurable_radialNorm {N : ℕ} :
    Measurable (radialNorm : (Fin N → ℝ) → ℝ) :=
  Real.continuous_sqrt.measurable.comp measurable_dotProduct_self

lemma radialNorm_mulVec {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : IsCoIsometry Q) (y : Fin N → ℝ) :
    radialNorm (Q *ᵥ y) = radialNorm y := by
  simp [radialNorm, dotProduct_mulVec_self hQ]

/-- Polar factorization with the radial weight `|y|`: for measurable `G`,
`∫⁻ G(y/|y|) |y| dγ = (∫⁻ |y| dγ) · ∫⁻ G dσ`, with `σ` the uniform law on the sphere. -/
theorem lintegral_normalizePi_mul_radialNorm_eq
    {N : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y) ∂(gaussianPi N) =
      (∫⁻ y, ENNReal.ofReal (radialNorm y) ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
  let R : (Fin N → ℝ) → ℝ≥0∞ := fun y => ENNReal.ofReal (radialNorm y)
  let W : (Fin N → ℝ) → ℝ≥0∞ := fun y => G (normalizePi y) * R y
  have hR : Measurable R :=
    ENNReal.measurable_ofReal.comp measurable_radialNorm
  have hW : Measurable W :=
    (hG.comp measurable_normalizePi).mul hR
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    intro Q
    have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
      isCoIsometry_transpose hQ
    have hmp := measurePreserving_mulVec hQT
    have hnorm : ∀ y : Fin N → ℝ,
        R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y := by
      intro y
      simp [R, radialNorm_mulVec hQT]
    have hcomp : ∀ y : Fin N → ℝ,
        W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y := by
      intro y
      simp [W]
      rw [hnorm]
    calc
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
          ∫⁻ y, W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) ∂(gaussianPi N) := by
            apply lintegral_congr
            intro y
            exact (hcomp y).symm
      _ = ∫⁻ y, W y ∂(gaussianPi N) := by
        conv_rhs => rw [← hmp.map_eq]
        rw [lintegral_map hW hmp.measurable]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
        G (normalizePi ((p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2)) * R p.2 := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
          (p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk measurable_snd)
    exact (hG.comp (measurable_normalizePi.comp hmul)).mul
      (hR.comp measurable_snd)
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar N)
      (ν := gaussianPi N)
      (f := fun Q y => G (normalizePi
        ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y)
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    simp only [hstep1]
    simp
  have hθ₀ : (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ⬝ᵥ
      (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) = 1 := by
    simp
  have hinner : ∀ᵐ y ∂(gaussianPi N),
      (∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N)) =
        haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hnormy := dotProduct_self_normalizePi hy
    have hQTpoint : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
        normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          (Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y := by
      intro Q
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
        isCoIsometry_transpose hQ
      exact normalizePi_mulVec hQT y
    have hslice : Measurable fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
        G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) :=
      measurable_haarSphereAvg_slice hG (normalizePi y)
    have hrewrite :
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y) =
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) * R y) := by
      funext Q
      rw [hQTpoint Q]
    rw [hrewrite, lintegral_mul_const _ hslice]
    simp only [haarSphereAvg, R]
    exact congrArg (fun a => a * ENNReal.ofReal (radialNorm y))
      (haarSphereAvg_congr hG hnormy hθ₀)
  have hconst :
      ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) =
      haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := by
    exact lintegral_const_mul _ hR
  calc
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y) ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) := by
          rw [hleft]
    _ = ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) := hswap
    _ = ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := hconst
    _ = (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
          rw [lintegral_sphereLaw_eq_haarSphereAvg hN hG hθ₀]
          ring

/-- Polar factorization with the radial weight `|y|^q`, for every `q : ℕ`.  It is used when the
Taylor expansion of the source is expanded after the signed kernel limit. -/
theorem lintegral_normalizePi_mul_radialNorm_pow_eq
    {N q : ℕ} (hN : 0 < N) {G : (Fin N → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N) =
      (∫⁻ y, ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
  let R : (Fin N → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (radialNorm y ^ q)
  let W : (Fin N → ℝ) → ℝ≥0∞ := fun y => G (normalizePi y) * R y
  have hR : Measurable R :=
    (measurable_radialNorm.pow_const q).ennreal_ofReal
  have hW : Measurable W :=
    (hG.comp measurable_normalizePi).mul hR
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    intro Q
    have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
      isCoIsometry_transpose hQ
    have hmp := measurePreserving_mulVec hQT
    have hnorm : ∀ y : Fin N → ℝ,
        R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y := by
      intro y
      simp [R, radialNorm_mulVec hQT]
    have hcomp : ∀ y : Fin N → ℝ,
        W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y := by
      intro y
      simp [W]
      rw [hnorm]
    calc
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
          ∫⁻ y, W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)
            ∂(gaussianPi N) := by
            apply lintegral_congr
            intro y
            exact (hcomp y).symm
      _ = ∫⁻ y, W y ∂(gaussianPi N) := by
        conv_rhs => rw [← hmp.map_eq]
        rw [lintegral_map hW hmp.measurable]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
        G (normalizePi ((p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2)) * R p.2 := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
          (p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk measurable_snd)
    exact (hG.comp (measurable_normalizePi.comp hmul)).mul
      (hR.comp measurable_snd)
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar N)
      (ν := gaussianPi N)
      (f := fun Q y => G (normalizePi
        ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y)
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    simp only [hstep1]
    simp
  have hθ₀ : (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ⬝ᵥ
      (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) = 1 := by
    simp
  have hinner : ∀ᵐ y ∂(gaussianPi N),
      (∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N)) =
        haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hnormy := dotProduct_self_normalizePi hy
    have hQTpoint : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
        normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          (Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y := by
      intro Q
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
        isCoIsometry_transpose hQ
      exact normalizePi_mulVec hQT y
    have hslice : Measurable fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
        G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) :=
      measurable_haarSphereAvg_slice hG (normalizePi y)
    have hrewrite :
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y) =
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) * R y) := by
      funext Q
      rw [hQTpoint Q]
    rw [hrewrite, lintegral_mul_const _ hslice]
    simp only [haarSphereAvg, R]
    exact congrArg (fun a => a * ENNReal.ofReal (radialNorm y ^ q))
      (haarSphereAvg_congr hG hnormy hθ₀)
  have hconst :
      ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) =
      haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := by
    exact lintegral_const_mul _ hR
  calc
    ∫⁻ y, G (normalizePi y) * ENNReal.ofReal (radialNorm y ^ q) ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) := by
          rw [hleft]
    _ = ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) := hswap
    _ = ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := hconst
    _ = (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
          rw [lintegral_sphereLaw_eq_haarSphereAvg hN hG hθ₀]
          ring

/-- Polar factorization for an arbitrary measurable rotation-invariant weight `R`:
`∫⁻ G(y/|y|) R(y) dγ = (∫⁻ R dγ) · ∫⁻ G dσ`.  This covers radial factors containing both a
polynomial moment and an inverse radius, as in the canonical two-slab remainder. -/
theorem lintegral_normalizePi_mul_invariantWeight_eq
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → ℝ≥0∞} (hG : Measurable G)
    {R : (Fin N → ℝ) → ℝ≥0∞} (hR : Measurable R)
    (hRinv : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y) :
    ∫⁻ y, G (normalizePi y) * R y ∂(gaussianPi N) =
      (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
  let W : (Fin N → ℝ) → ℝ≥0∞ := fun y => G (normalizePi y) * R y
  have hW : Measurable W :=
    (hG.comp measurable_normalizePi).mul hR
  have hstep1 : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    intro Q
    have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
    have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
      isCoIsometry_transpose hQ
    have hnorm : ∀ y : Fin N → ℝ,
        R ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = R y := by
      intro y
      exact hRinv Q y
    calc
      ∫⁻ y, G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) *
          R y ∂(gaussianPi N) =
          ∫⁻ y, W ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)
            ∂(gaussianPi N) := by
            apply lintegral_congr
            intro y
            simp only [W]
            rw [hnorm]
      _ = ∫⁻ y, W y ∂(gaussianPi N) := by
        have hmp := measurePreserving_mulVec hQT
        conv_rhs => rw [← hmp.map_eq]
        rw [lintegral_map hW hmp.measurable]
  have hjoint : Measurable fun p :
      Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
        G (normalizePi ((p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2)) * R p.2 := by
    have hmul : Measurable fun p :
        Matrix.orthogonalGroup (Fin N) ℝ × (Fin N → ℝ) =>
          (p.1 : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ p.2 :=
      measurable_transpose_mulVec.comp
        ((measurable_orthogonalGroup_coe.comp measurable_fst).prodMk measurable_snd)
    exact (hG.comp (measurable_normalizePi.comp hmul)).mul
      (hR.comp measurable_snd)
  have hswap :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) :=
    lintegral_lintegral_swap (μ := Matrix.orthogonalHaar N)
      (ν := gaussianPi N)
      (f := fun Q y => G (normalizePi
        ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y)
      hjoint.aemeasurable
  have hleft :
      ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by
    simp only [hstep1]
    simp
  have hθ₀ : (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) ⬝ᵥ
      (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) = 1 := by
    simp
  have hinner : ∀ᵐ y ∂(gaussianPi N),
      (∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N)) =
        haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y := by
    filter_upwards [ae_ne_zero_gaussianPi hN] with y hy
    have hnormy := dotProduct_self_normalizePi hy
    have hQTpoint : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ,
        normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) =
          (Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y := by
      intro Q
      have hQ : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ) :=
        (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 Q.2
      have hQT : IsCoIsometry (Q : Matrix (Fin N) (Fin N) ℝ).transpose :=
        isCoIsometry_transpose hQ
      exact normalizePi_mulVec hQT y
    have hslice : Measurable fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
        G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) :=
      measurable_haarSphereAvg_slice hG (normalizePi y)
    have hrewrite :
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G (normalizePi ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y) =
        (fun Q : Matrix.orthogonalGroup (Fin N) ℝ =>
          G ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ normalizePi y) * R y) := by
      funext Q
      rw [hQTpoint Q]
    rw [hrewrite, lintegral_mul_const _ hslice]
    exact congrArg (fun a => a * R y)
      (haarSphereAvg_congr hG hnormy hθ₀)
  have hconst :
      ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) =
      haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := by
    exact lintegral_const_mul _ hR
  calc
    ∫⁻ y, G (normalizePi y) * R y ∂(gaussianPi N) =
        ∫⁻ y, W y ∂(gaussianPi N) := by rfl
    _ = ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          ∫⁻ y, G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(gaussianPi N) ∂(Matrix.orthogonalHaar N) := by
          rw [hleft]
    _ = ∫⁻ y, ∫⁻ Q : Matrix.orthogonalGroup (Fin N) ℝ,
          G (normalizePi
              ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y)) * R y
            ∂(Matrix.orthogonalHaar N) ∂(gaussianPi N) := hswap
    _ = ∫⁻ y, haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) * R y
        ∂(gaussianPi N) := by
          apply lintegral_congr_ae hinner
    _ = haarSphereAvg N G (Pi.single (⟨0, hN⟩ : Fin N) (1 : ℝ)) *
        ∫⁻ y, R y ∂(gaussianPi N) := hconst
    _ = (∫⁻ y, R y ∂(gaussianPi N)) *
        ∫⁻ θ, G θ ∂(sphereLaw N) := by
          rw [lintegral_sphereLaw_eq_haarSphereAvg hN hG hθ₀]
          ring

/-- Two-source polar factorization: for two independent Gaussians `x, y` and rotation-invariant
weights `R_a, R_b`, `∫⁻∫⁻ G(x/|x|, y/|y|) R_a(x) R_b(y)` equals
`(∫⁻ R_a dγ)(∫⁻ R_b dγ) ∫⁻∫⁻ G dσ dσ`. -/
theorem lintegral_prod_normalizePi_mul_invariantWeights_eq
    {N : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2))
    {Ra Rb : (Fin N → ℝ) → ℝ≥0∞}
    (hRa : Measurable Ra) (hRb : Measurable Rb)
    (hRai : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ x,
      Ra ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ x) = Ra x)
    (hRbi : ∀ Q : Matrix.orthogonalGroup (Fin N) ℝ, ∀ y,
      Rb ((Q : Matrix (Fin N) (Fin N) ℝ).transpose *ᵥ y) = Rb y) :
    ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) * Ra x * Rb y
        ∂(gaussianPi N) ∂(gaussianPi N) =
      (∫⁻ x, Ra x ∂(gaussianPi N)) *
        (∫⁻ y, Rb y ∂(gaussianPi N)) *
          ∫⁻ θ, ∫⁻ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
  let A : ℝ≥0∞ := ∫⁻ x, Ra x ∂(gaussianPi N)
  let B : ℝ≥0∞ := ∫⁻ y, Rb y ∂(gaussianPi N)
  let H : (Fin N → ℝ) → ℝ≥0∞ := fun θ =>
    ∫⁻ φ, G θ φ ∂(sphereLaw N)
  have hGslice (x : Fin N → ℝ) :
      Measurable (fun y : Fin N → ℝ => G (normalizePi x) (normalizePi y)) := by
    exact hG.comp
      (measurable_const.prodMk measurable_normalizePi)
  have hGslice_angle (x : Fin N → ℝ) :
      Measurable (fun φ : Fin N → ℝ => G (normalizePi x) φ) := by
    exact hG.comp (measurable_const.prodMk measurable_id)
  have hinner (x : Fin N → ℝ) :
      ∫⁻ y, G (normalizePi x) (normalizePi y) * Rb y ∂(gaussianPi N) =
        B * ∫⁻ φ, G (normalizePi x) φ ∂(sphereLaw N) := by
    simpa [B] using
      (lintegral_normalizePi_mul_invariantWeight_eq
        (N := N) hN (G := fun φ => G (normalizePi x) φ)
        (hGslice_angle x) hRb (fun Q y => hRbi Q y))
  have houter : Measurable H :=
    hG.lintegral_prod_right'
  have hHnorm : Measurable (fun x : Fin N → ℝ => H (normalizePi x)) :=
    houter.comp measurable_normalizePi
  have hbase : Measurable
      (fun x : Fin N → ℝ => H (normalizePi x) * Ra x) :=
    hHnorm.mul hRa
  have hinner_meas (x : Fin N → ℝ) :
      Measurable (fun y : Fin N → ℝ =>
        G (normalizePi x) (normalizePi y) * Rb y) :=
    (hGslice x).mul hRb
  calc
    ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) * Ra x * Rb y
        ∂(gaussianPi N) ∂(gaussianPi N) =
      ∫⁻ x, (∫⁻ y,
        G (normalizePi x) (normalizePi y) * Rb y ∂(gaussianPi N)) * Ra x
        ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          calc
            ∫⁻ y, G (normalizePi x) (normalizePi y) * Ra x * Rb y
                ∂(gaussianPi N) =
              ∫⁻ y, (G (normalizePi x) (normalizePi y) * Rb y) * Ra x
                ∂(gaussianPi N) := by
                  apply lintegral_congr
                  intro y
                  ring
            _ = (∫⁻ y, G (normalizePi x) (normalizePi y) * Rb y
                ∂(gaussianPi N)) * Ra x :=
              lintegral_mul_const (Ra x) (hinner_meas x)
    _ = ∫⁻ x, (B * ∫⁻ φ, G (normalizePi x) φ ∂(sphereLaw N)) * Ra x
        ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          rw [hinner]
    _ = ∫⁻ x, B * (H (normalizePi x) * Ra x) ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          dsimp [H]
          ring
    _ = B * ∫⁻ x, H (normalizePi x) * Ra x ∂(gaussianPi N) :=
      lintegral_const_mul B hbase
    _ = B * (A * ∫⁻ θ, H θ ∂(sphereLaw N)) := by
      congr 1
      simpa [A] using
        (lintegral_normalizePi_mul_invariantWeight_eq
          (N := N) hN (G := H) houter hRa (fun Q x => hRai Q x))
    _ = A * B * ∫⁻ θ, ∫⁻ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
      dsimp [H]
      ring

/-- Two-source polar factorization with the radial monomials `|x|^a` and `|y|^b`. -/
theorem lintegral_prod_normalizePi_mul_radialNorm_pow_eq
    {N a b : ℕ} (hN : 0 < N)
    {G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ≥0∞}
    (hG : Measurable (fun p : (Fin N → ℝ) × (Fin N → ℝ) => G p.1 p.2)) :
    ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) *
          ENNReal.ofReal (radialNorm x ^ a) *
          ENNReal.ofReal (radialNorm y ^ b)
        ∂(gaussianPi N) ∂(gaussianPi N) =
      (∫⁻ x, ENNReal.ofReal (radialNorm x ^ a) ∂(gaussianPi N)) *
        (∫⁻ y, ENNReal.ofReal (radialNorm y ^ b) ∂(gaussianPi N)) *
          ∫⁻ θ, ∫⁻ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
  let Ra : (Fin N → ℝ) → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (radialNorm x ^ a)
  let Rb : (Fin N → ℝ) → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (radialNorm y ^ b)
  let A : ℝ≥0∞ := ∫⁻ x, Ra x ∂(gaussianPi N)
  let B : ℝ≥0∞ := ∫⁻ y, Rb y ∂(gaussianPi N)
  let H : (Fin N → ℝ) → ℝ≥0∞ := fun θ =>
    ∫⁻ φ, G θ φ ∂(sphereLaw N)
  have hRa : Measurable Ra :=
    (measurable_radialNorm.pow_const a).ennreal_ofReal
  have hRb : Measurable Rb :=
    (measurable_radialNorm.pow_const b).ennreal_ofReal
  have hGslice (x : Fin N → ℝ) :
      Measurable (fun y : Fin N → ℝ => G (normalizePi x) (normalizePi y)) := by
    exact hG.comp
      (measurable_const.prodMk measurable_normalizePi)
  have hGslice_angle (x : Fin N → ℝ) :
      Measurable (fun φ : Fin N → ℝ => G (normalizePi x) φ) := by
    exact hG.comp (measurable_const.prodMk measurable_id)
  have hinner (x : Fin N → ℝ) :
      ∫⁻ y, G (normalizePi x) (normalizePi y) * Rb y ∂(gaussianPi N) =
        B * ∫⁻ φ, G (normalizePi x) φ ∂(sphereLaw N) := by
    simpa [B, Rb] using
      (lintegral_normalizePi_mul_radialNorm_pow_eq
        (N := N) (q := b) hN (G := fun φ => G (normalizePi x) φ)
        (hGslice_angle x))
  have houter : Measurable H :=
    hG.lintegral_prod_right'
  have hHnorm : Measurable (fun x : Fin N → ℝ => H (normalizePi x)) :=
    houter.comp measurable_normalizePi
  have hbase : Measurable
      (fun x : Fin N → ℝ => H (normalizePi x) * Ra x) :=
    hHnorm.mul hRa
  have hinner_meas (x : Fin N → ℝ) :
      Measurable (fun y : Fin N → ℝ =>
        G (normalizePi x) (normalizePi y) * Rb y) :=
    (hGslice x).mul hRb
  calc
    ∫⁻ x, ∫⁻ y,
        G (normalizePi x) (normalizePi y) * Ra x * Rb y
        ∂(gaussianPi N) ∂(gaussianPi N) =
      ∫⁻ x, (∫⁻ y,
        G (normalizePi x) (normalizePi y) * Rb y ∂(gaussianPi N)) * Ra x
        ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          calc
            ∫⁻ y, G (normalizePi x) (normalizePi y) * Ra x * Rb y
                ∂(gaussianPi N) =
              ∫⁻ y, (G (normalizePi x) (normalizePi y) * Rb y) * Ra x
                ∂(gaussianPi N) := by
                  apply lintegral_congr
                  intro y
                  ring
            _ = (∫⁻ y, G (normalizePi x) (normalizePi y) * Rb y
                ∂(gaussianPi N)) * Ra x :=
              lintegral_mul_const (Ra x) (hinner_meas x)
    _ = ∫⁻ x, (B * ∫⁻ φ, G (normalizePi x) φ ∂(sphereLaw N)) * Ra x
        ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          rw [hinner]
    _ = ∫⁻ x, B * (H (normalizePi x) * Ra x) ∂(gaussianPi N) := by
          apply lintegral_congr
          intro x
          dsimp [H]
          ring
    _ = B * ∫⁻ x, H (normalizePi x) * Ra x ∂(gaussianPi N) :=
      lintegral_const_mul B hbase
    _ = B * (A * ∫⁻ θ, H θ ∂(sphereLaw N)) := by
      congr 1
      simpa [A, Ra] using
        (lintegral_normalizePi_mul_radialNorm_pow_eq
          (N := N) (q := a) hN (G := H) houter)
    _ = A * B * ∫⁻ θ, ∫⁻ φ, G θ φ ∂(sphereLaw N) ∂(sphereLaw N) := by
      dsimp [H]
      ring

end
end UniqueGames.EldanMoshkovitz
