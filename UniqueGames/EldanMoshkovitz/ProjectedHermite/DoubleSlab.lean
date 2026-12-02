import UniqueGames.EldanMoshkovitz.ProjectedHermite.Slab
import UniqueGames.EldanMoshkovitz.Slab.DoubleArbitraryLimit

/-!
# The `h₁` two-slab limit

This file specializes the codimension-two slab limit for an arbitrary non-collinear pair
(`tendsto_double_slab_integral_of_noncollinear`) to the projected-Hermite kernel in
Proposition 6.2.1 of Eldan–Moshkovitz.  The factor `π / 2` is the normalization in the paper's
definition of `h₁`; the full tensor index stays summed inside the limit.
-/

open scoped BigOperators ENNReal Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The two-slab limit for the paper's `h₁`.  Let `x, y ∈ ℝ^{N+2}` be nonzero and non-collinear,
and `ρ = ⟨x/|x|, y/|y|⟩`.  There is a co-isometry `Q` sending `e_N` to `x/|x|` and the unit
vector `stdPair ρ` (in the span of `e_N, e_{N+1}`) to `y/|y|`, such that, as `ε → 0⁺`,
`(π / (2ε²)) 𝔼_θ [1{|⟨x,θ⟩| ≤ ε, |⟨y,θ⟩| ≤ ε} ⟨P_{θ^⊥} H_k(x), P_{θ^⊥} H_k(y)⟩]`, with `θ`
uniform on the sphere, tends to
`N / (|x| |y| √(1 - ρ²)) · 𝔼_θ ⟨P_{(Qθ)^⊥} H_k(x), P_{(Qθ)^⊥} H_k(y)⟩`, with `θ` uniform on the
codimension-two coordinate equator `equatorialLaw2 N`. -/
theorem exists_projectedHermiteKernel_two_slab_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 2) → ℝ} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : (normalizePi x ⬝ᵥ normalizePi y) ^ 2 < 1) :
    ∃ Q : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.castSucc (Fin.last N)) (1 : ℝ) = normalizePi x ∧
        Q *ᵥ Gaussian.stdPair (normalizePi x ⬝ᵥ normalizePi y)
            (Fin.castSucc (Fin.last N)) (Fin.last (N + 1)) = normalizePi y ∧
        Tendsto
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
            ∫ θ,
              (∑ I : Fin k → Fin (N + 2),
                applyTensor (projPerpMatrix (Q *ᵥ θ))
                  (hermiteTensorEntry (k := k) x) I *
                  applyTensor (projPerpMatrix (Q *ᵥ θ))
                    (hermiteTensorEntry (k := k) y) I)
              ∂(equatorialLaw2 N))) := by
  let G : (Fin (N + 2) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 2),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
  have hG : Continuous G := by
    dsimp [G]
    exact continuous_projectedHermiteKernel_integrand x y
  obtain ⟨Q, hQ, hQx, hQy, hlim⟩ :=
    tendsto_double_slab_integral_of_noncollinear hN hx hy hxy hG
  let ρ : ℝ := normalizePi x ⬝ᵥ normalizePi y
  let δ : ℝ := Real.sqrt (1 - ρ ^ 2)
  have hρsq : ρ ^ 2 < 1 := by
    simpa [ρ] using hxy
  have hδ : 0 < δ := by
    dsimp [δ]
    exact Real.sqrt_pos.2 (by linarith)
  have hax : 0 < radialNorm x := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hx)
  have hay : 0 < radialNorm y := by
    exact Real.sqrt_pos.2 (dotProduct_self_pos hy)
  have hden : 0 < radialNorm x * radialNorm y *
      Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2) := by
    simpa [ρ, δ] using mul_pos (mul_pos hax hay) hδ
  have hscaled := hlim.const_mul (Real.pi / 2)
  have hcongr :
      (fun ε : ℝ =>
        (Real.pi / 2) *
          ((1 / ε ^ 2) * ∫ θ,
            (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
              ∂(sphereLaw (N + 2)))) =ᶠ[
                𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)]
      (fun ε : ℝ =>
        (Real.pi / (2 * ε ^ 2)) * ∫ θ,
          (if |x ⬝ᵥ θ| ≤ ε ∧ |y ⬝ᵥ θ| ≤ ε then G θ else 0)
            ∂(sphereLaw (N + 2))) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    field_simp [ne_of_gt hε]
  have htarget :
      (Real.pi / 2) *
          (((2 * (N : ℝ) / Real.pi) /
            (radialNorm x * radialNorm y * δ)) *
            ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N)) =
        (((N : ℝ) /
          (radialNorm x * radialNorm y *
            Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2))) *
          ∫ θ, G (Q *ᵥ θ) ∂(equatorialLaw2 N)) := by
    rw [show δ = Real.sqrt (1 - (normalizePi x ⬝ᵥ normalizePi y) ^ 2) by rfl]
    field_simp [Real.pi_ne_zero, ne_of_gt hden]
  refine ⟨Q, hQ, hQx, hQy, ?_⟩
  have hfinal := hscaled.congr' hcongr
  rw [htarget] at hfinal
  simpa [G] using hfinal

end
end UniqueGames.EldanMoshkovitz
