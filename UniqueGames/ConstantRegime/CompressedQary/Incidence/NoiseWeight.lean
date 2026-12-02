import UniqueGames.ConstantRegime.CompressedQary.Core.SmallQueryNoise
import UniqueGames.ConstantRegime.CompressedQary.Incidence.TwoSidedWeighted

/-!
# Kernel-weighted incidence sampler

This file defines the incidence edge distribution that is uniform on the outer incidence and
quotient patch, and uses the `ρ`-noise kernel on the small-query coordinate.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

namespace AffineProjectionIncidenceCompressedEdge

variable {q D r R : ℕ} [NeZero q] {G : AffineProjectionOuter q D}

/-- Product representation separating the outer/patch base from the small-query noise. -/
def incidenceBaseNoiseEquiv :
    AffineProjectionIncidenceCompressedEdge G r ≃
      (((G.U × Fin D) × QuotientPatch q G.b r) × SmallQuery q r) where
  toFun e := (((e.u, e.k), e.P), e.noise)
  invFun p := ⟨p.1.1.1, p.1.1.2, p.1.2, p.2⟩
  left_inv e := by
    cases e
    rfl
  right_inv p := by
    rcases p with ⟨⟨⟨u, k⟩, patch⟩, noise⟩
    rfl

/--
Incidence edge weight with uniform outer/patch base and `ρ`-noise on the local-noise coordinate.
-/
def incidenceNoiseWeight
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (e : AffineProjectionIncidenceCompressedEdge G r) : NNReal :=
  ⟨((Fintype.card ((G.U × Fin D) × QuotientPatch q G.b r) : ℝ)⁻¹) *
      SmallQuery.noiseKernel ιA ρ e.noise,
    by
      exact mul_nonneg (inv_nonneg.mpr (by positivity))
        (SmallQuery.noiseKernel_nonneg_of_unitInterval ιA hρ e.noise)⟩

@[simp]
theorem incidenceNoiseWeight_coe
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (e : AffineProjectionIncidenceCompressedEdge G r) :
    (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) =
      ((Fintype.card ((G.U × Fin D) × QuotientPatch q G.b r) : ℝ)⁻¹) *
        SmallQuery.noiseKernel ιA ρ e.noise :=
  rfl

/-- The kernel-weighted incidence sampler has total mass one. -/
theorem incidenceNoiseWeight_sum_eq_one
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    (∑ e : AffineProjectionIncidenceCompressedEdge G r,
      (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ)) = 1 := by
  classical
  let B := (G.U × Fin D) × QuotientPatch q G.b r
  let K := SmallQuery q r
  have hcardB : (Fintype.card B : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum_equiv :
      (∑ e : AffineProjectionIncidenceCompressedEdge G r,
        (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ)) =
      ∑ p : B × K,
        ((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2 := by
    exact Fintype.sum_equiv
      (incidenceBaseNoiseEquiv (G := G) (r := r))
      (fun e : AffineProjectionIncidenceCompressedEdge G r =>
        (incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ))
      (fun p : B × K =>
        ((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2)
      (by
        intro e
        rfl)
  rw [hsum_equiv]
  rw [Fintype.sum_prod_type]
  calc
    ∑ b : B, ∑ η : K,
        (Fintype.card B : ℝ)⁻¹ * SmallQuery.noiseKernel ιA ρ η
      =
    ∑ _b : B, (Fintype.card B : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro b _hb
      rw [← Finset.mul_sum]
      rw [SmallQuery.sum_noiseKernel_eq_one (q := q) (r := r) (R := R) ιA ρ]
      ring
    _ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hcardB]

/--
The kernel-weighted incidence sampler has the same outer-incidence marginal as the uniform
outer sampler.
-/
theorem incidenceNoiseWeight_incidenceMarginal_eq_outerUniform
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (Sat : G.U → Fin D → Prop) [∀ (u : G.U) (k : Fin D), Decidable (Sat u k)] :
    CompatibleEdgeMass.weightedMass
        (incidenceNoiseWeight (G := G) (r := r) ιA hρ)
        (fun e : AffineProjectionIncidenceCompressedEdge G r => Sat e.u e.k)
      =
    Probability.avg (fun uk : G.U × Fin D => if Sat uk.1 uk.2 then (1 : ℝ) else 0) := by
  classical
  let B := (G.U × Fin D) × QuotientPatch q G.b r
  let K := SmallQuery q r
  have hbase :
      CompatibleEdgeMass.weightedMass
          (incidenceNoiseWeight (G := G) (r := r) ιA hρ)
          (fun e : AffineProjectionIncidenceCompressedEdge G r => Sat e.u e.k)
        =
      Probability.avg (fun b : B => if Sat b.1.1 b.1.2 then (1 : ℝ) else 0) := by
    unfold CompatibleEdgeMass.weightedMass CompatibleEdgeMass.weightedValue Probability.avg
    have hsum_equiv :
        (∑ e : AffineProjectionIncidenceCompressedEdge G r,
            ((incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
              if Sat e.u e.k then (1 : ℝ) else 0)) =
        ∑ p : B × K,
            (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2) *
              (if Sat p.1.1.1 p.1.1.2 then (1 : ℝ) else 0) := by
      exact Fintype.sum_equiv
        (incidenceBaseNoiseEquiv (G := G) (r := r))
        (fun e : AffineProjectionIncidenceCompressedEdge G r =>
          ((incidenceNoiseWeight (G := G) (r := r) ιA hρ e : ℝ) *
            if Sat e.u e.k then (1 : ℝ) else 0))
        (fun p : B × K =>
          (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ p.2) *
            (if Sat p.1.1.1 p.1.1.2 then (1 : ℝ) else 0))
        (by intro e; rfl)
    rw [hsum_equiv]
    rw [Fintype.sum_prod_type]
    calc
      ∑ b : B, ∑ η : K,
          (((Fintype.card B : ℝ)⁻¹) * SmallQuery.noiseKernel ιA ρ η) *
            (if Sat b.1.1 b.1.2 then (1 : ℝ) else 0)
        =
      ∑ b : B,
          (Fintype.card B : ℝ)⁻¹ * (if Sat b.1.1 b.1.2 then (1 : ℝ) else 0) := by
        apply Finset.sum_congr rfl
        intro b _hb
        rw [← Finset.sum_mul]
        rw [← Finset.mul_sum]
        rw [SmallQuery.sum_noiseKernel_eq_one (q := q) (r := r) (R := R) ιA ρ]
        ring
      _ =
      (∑ b : B, if Sat b.1.1 b.1.2 then (1 : ℝ) else 0) /
          (Fintype.card B : ℝ) := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro b _hb
        ring
  rw [hbase]
  exact avg_prod_ignore_right
    (α := G.U × Fin D) (β := QuotientPatch q G.b r)
    (fun uk : G.U × Fin D => if Sat uk.1 uk.2 then (1 : ℝ) else 0)

/-- The kernel-weighted incidence sampler satisfies the marginal-domination hypothesis. -/
theorem incidenceNoiseWeight_incidenceMarginalDominated
    [Nonempty ((G.U × Fin D) × QuotientPatch q G.b r)]
    [Nonempty (QuotientPatch q G.b r)]
    (ιA : SmallLabelSpace q r ≃ Fin R) {ρ : ℝ}
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    IncidenceMarginalDominated
      (G := G) (r := r) (incidenceNoiseWeight (G := G) (r := r) ιA hρ) := by
  intro Sat hSat
  let := hSat
  exact le_of_eq
    (incidenceNoiseWeight_incidenceMarginal_eq_outerUniform
      (G := G) (r := r) ιA hρ Sat)

end AffineProjectionIncidenceCompressedEdge

end

end UniqueGames.ConstantRegime
