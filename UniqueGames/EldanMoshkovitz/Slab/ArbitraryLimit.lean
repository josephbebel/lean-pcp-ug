import UniqueGames.EldanMoshkovitz.Slab.EquatorialLimit

/-!
# The one-slab limit for an arbitrary normal

This file extends the coordinate one-slab limit of Proposition 6.2.2 of Eldan–Moshkovitz,
*Reduction From Non-Unique Games To Boolean Unique Games*, to a nonzero normal vector `x`.  An
orthogonal map `Q` sends the last coordinate axis to the normalized normal; the sphere-law change
of variables then rescales the slab width by `radialNorm x`.  The limit is expressed as an
average of `G ∘ Q` over the coordinate equator law `equatorialLaw N (Fin.last N)`, without
conditional measures or a coarea formula.
-/

namespace UniqueGames.EldanMoshkovitz

open scoped BigOperators ENNReal Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

noncomputable section

/-- Proposition 6.2.2, one-slab step for a nonzero normal `x`: there is a co-isometry `Q` with
`Q e_last = x / ‖x‖` such that, for continuous `G`, as `ε → 0⁺`,
`ε⁻¹ ∫ 1{|⟨x, θ⟩| ≤ ε} G(θ) dσ(θ)` tends to
`‖x‖⁻¹ · (2/√(2π)) · E‖y‖ · ∫ G(Q θ) d(equatorialLaw N (Fin.last N))(θ)`, where `y` is a standard
Gaussian vector in `ℝᴺ`. -/
theorem tendsto_slab_integral_of_nonzero
    {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ} (hx : x ≠ 0)
    {G : (Fin (N + 1) → ℝ) → ℝ} (hG : Continuous G) :
    ∃ Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.last N) (1 : ℝ) = normalizePi x ∧
        Tendsto
          (fun ε : ℝ =>
            (1 / ε) * ∫ θ,
              (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
                ∂(sphereLaw (N + 1)))
          (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
          (𝓝 ((1 / radialNorm x) *
            ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
              (∫ y, radialNorm y ∂(gaussianPi N)) *
                ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw N (Fin.last N))))) := by
  have hs : Real.sqrt (x ⬝ᵥ x) ≠ 0 :=
    (Real.sqrt_ne_zero').2 (dotProduct_self_pos hx)
  have hunit : normalizePi x ⬝ᵥ normalizePi x = 1 :=
    dotProduct_self_normalizePi hx
  obtain ⟨Q, hQ, hQmap⟩ := exists_rotation_map
    (u := normalizePi x)
    (v := Pi.single (Fin.last N) (1 : ℝ))
    hunit (by simp)
  have hdecomp : radialNorm x • normalizePi x = x := by
    funext i
    simp only [radialNorm, normalizePi, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hs, one_mul]
  have hrpos : 0 < radialNorm x := by
    dsimp [radialNorm]
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  let H : (Fin (N + 1) → ℝ) → ℝ :=
    fun φ => G (Q *ᵥ φ)
  have hQcont : Continuous (fun φ : Fin (N + 1) → ℝ => Q *ᵥ φ) := by
    refine continuous_pi (fun i => ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ (fun j _ =>
      continuous_const.mul (continuous_apply j))
  have hH : Continuous H := by
    dsimp [H]
    exact hG.comp hQcont
  have hdot : ∀ φ : Fin (N + 1) → ℝ,
      x ⬝ᵥ (Q *ᵥ φ) = radialNorm x * φ (Fin.last N) := by
    intro φ
    calc
      x ⬝ᵥ (Q *ᵥ φ) =
          (radialNorm x • normalizePi x) ⬝ᵥ (Q *ᵥ φ) := by rw [hdecomp]
      _ = radialNorm x * (normalizePi x ⬝ᵥ (Q *ᵥ φ)) := by
        rw [smul_dotProduct]
        rfl
      _ = radialNorm x *
          ((Q *ᵥ Pi.single (Fin.last N) 1) ⬝ᵥ (Q *ᵥ φ)) := by rw [hQmap]
      _ = radialNorm x *
          ((Pi.single (Fin.last N) 1) ⬝ᵥ φ) := by
        rw [dotProduct_mulVec_mulVec hQ]
      _ = radialNorm x * φ (Fin.last N) := by
        rw [single_dotProduct_one]
  have hsource : ∀ ε : ℝ,
      ∫ θ, (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
          ∂(sphereLaw (N + 1)) =
        ∫ φ, (if |φ (Fin.last N)| ≤ ε / radialNorm x then
          H φ else 0) ∂(sphereLaw (N + 1)) := by
    intro ε
    have hdotmeas : Measurable (fun θ : Fin (N + 1) → ℝ => x ⬝ᵥ θ) := by
      simpa [dotProduct_comm] using (measurable_dotProduct_right x)
    have hcond : MeasurableSet {θ : Fin (N + 1) → ℝ | |x ⬝ᵥ θ| ≤ ε} := by
      exact measurableSet_le (measurable_abs.comp hdotmeas) measurable_const
    have hmeas : Measurable (fun θ : Fin (N + 1) → ℝ =>
        if |x ⬝ᵥ θ| ≤ ε then G θ else 0) := by
      exact Measurable.ite hcond hG.measurable measurable_const
    have hrot := integral_comp_mulVec_sphereLaw hQ
      (G := fun θ => if |x ⬝ᵥ θ| ≤ ε then G θ else 0) hmeas
    rw [← hrot]
    apply integral_congr_ae
    filter_upwards [] with φ
    rw [hdot]
    have heq : (|radialNorm x * φ (Fin.last N)| ≤ ε) ↔
        (|φ (Fin.last N)| ≤ ε / radialNorm x) := by
      rw [abs_mul, abs_of_pos hrpos]
      simpa [mul_comm] using (le_div_iff₀ hrpos).symm
    simp only [heq]
    rfl
  have hcoord := tendsto_coordinate_slab_integral_equatorialLaw hN hH
  have hscale : Tendsto (fun ε : ℝ => ε / radialNorm x)
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
      (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (id : ℝ → ℝ) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        tendsto_id
      have h0 : Tendsto (fun ε : ℝ => ε / radialNorm x)
          (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
        simpa using hid.div_const (radialNorm x)
      exact h0.mono_left
        (nhdsWithin_le_nhds : 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp hε) hrpos)
  have hcomp := hcoord.comp hscale
  have hscaled :
      Tendsto
        (fun ε : ℝ =>
          (1 / radialNorm x) *
            ((1 / (ε / radialNorm x)) *
              ∫ φ, (if |φ (Fin.last N)| ≤ ε / radialNorm x then
                H φ else 0) ∂(sphereLaw (N + 1))))
        (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ))
        (𝓝 ((1 / radialNorm x) *
          ((2 * (Real.sqrt (2 * Real.pi))⁻¹) *
            (∫ y, radialNorm y ∂(gaussianPi N)) *
              ∫ θ, H θ ∂(equatorialLaw N (Fin.last N))))) := by
    simpa [Function.comp_def] using
      (hcomp.const_mul (1 / radialNorm x))
  have hcongr :
      (fun ε : ℝ =>
        (1 / radialNorm x) *
          ((1 / (ε / radialNorm x)) *
            ∫ φ, (if |φ (Fin.last N)| ≤ ε / radialNorm x then
              H φ else 0) ∂(sphereLaw (N + 1)))) =ᶠ[
            𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)]
      (fun ε : ℝ =>
        (1 / ε) * ∫ θ,
          (if |x ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 1))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hsource ε]
    field_simp [ne_of_gt (Set.mem_Ioi.mp hε), ne_of_gt hrpos]
  refine ⟨Q, hQ, hQmap, ?_⟩
  have hfinal := hscaled.congr' hcongr
  simpa [H] using hfinal

end
end UniqueGames.EldanMoshkovitz
