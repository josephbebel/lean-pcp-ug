import UniqueGames.EldanMoshkovitz.Slab.ArbitraryLimit
import UniqueGames.EldanMoshkovitz.ProjectedHermite.Kernel

/-!
# The `h₂` one-slab limit

This file specializes the one-slab limit for an arbitrary direction to the projected-Hermite
kernel in Proposition 6.2.1 of Eldan–Moshkovitz.  The full tensor index stays summed inside the
limit; the kernel is not expanded in sources or frequencies.
-/

open scoped BigOperators ENNReal Topology
open BigOperators Finset MeasureTheory ProbabilityTheory Matrix Set Filter

namespace UniqueGames.EldanMoshkovitz

noncomputable section

/-- The projected-Hermite kernel `θ ↦ ⟨P_{θ^⊥} H_k(x), P_{θ^⊥} H_k(y)⟩` is continuous in `θ`.
The slab limit needs continuity; `UniqueGames.EldanMoshkovitz.ProjectedHermite.Kernel` gives
only measurability. -/
lemma continuous_projectedHermiteKernel_integrand {N k : ℕ}
    (x y : Fin (N + 1) → ℝ) :
    Continuous (fun θ : Fin (N + 1) → ℝ =>
      ∑ I : Fin k → Fin (N + 1),
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
          applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I) := by
  have hproj (a b : Fin (N + 1)) :
      Continuous (fun θ : Fin (N + 1) → ℝ => projPerpMatrix θ a b) := by
    unfold projPerpMatrix
    change Continuous (fun θ : Fin (N + 1) → ℝ =>
      (if a = b then (1 : ℝ) else 0) - θ a * θ b)
    fun_prop
  have happly (W : (Fin k → Fin (N + 1)) → ℝ) (I : Fin k → Fin (N + 1)) :
      Continuous (fun θ : Fin (N + 1) → ℝ =>
        applyTensor (projPerpMatrix θ) W I) := by
    unfold applyTensor
    apply continuous_finsetSum
    intro J hJ
    have hprod : Continuous (fun θ : Fin (N + 1) → ℝ =>
        ∏ j, projPerpMatrix θ (J j) (I j)) :=
      continuous_finsetProd _ fun j _ => hproj (J j) (I j)
    exact (continuous_const (y := W J)).mul hprod
  apply continuous_finsetSum
  intro I hI
  exact (happly (hermiteTensorEntry (k := k) x) I).mul
    (happly (hermiteTensorEntry (k := k) y) I)

/-- The paper's `h₂` slab term.  For `x ≠ 0` there is a co-isometry `Q` with `Q e_N = x/|x|`
such that, as `ε → 0⁺`,
`(√(2π)/ε) 𝔼_θ [1{|⟨x,θ⟩| ≤ ε} ⟨P_{θ^⊥} H_k(x), P_{θ^⊥} H_k(y)⟩]`, with `θ` uniform on the
sphere, tends to
`(√(2π)/|x|) · (2/√(2π)) 𝔼|z| · 𝔼_θ ⟨P_{(Qθ)^⊥} H_k(x), P_{(Qθ)^⊥} H_k(y)⟩`, with `z` a standard
Gaussian in `ℝ^N` and `θ` uniform on the equator orthogonal to `e_N`.  The limit is the
arbitrary-direction slab limit of Proposition 6.2.2. -/
theorem exists_projectedHermiteKernel_one_slab_limit
    {N k : ℕ} (hN : 0 < N)
    {x y : Fin (N + 1) → ℝ} (hx : x ≠ 0) :
    ∃ Q : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      IsCoIsometry Q ∧
        Q *ᵥ Pi.single (Fin.last N) (1 : ℝ) = normalizePi x ∧
        Tendsto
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
                ∫ θ,
                  (∑ I : Fin k → Fin (N + 1),
                    applyTensor (projPerpMatrix (Q *ᵥ θ))
                      (hermiteTensorEntry (k := k) x) I *
                      applyTensor (projPerpMatrix (Q *ᵥ θ))
                        (hermiteTensorEntry (k := k) y) I)
                    ∂(equatorialLaw N (Fin.last N))))) := by
  let G : (Fin (N + 1) → ℝ) → ℝ := fun θ =>
    ∑ I : Fin k → Fin (N + 1),
      applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) x) I *
        applyTensor (projPerpMatrix θ) (hermiteTensorEntry (k := k) y) I
  have hG : Continuous G := by
    dsimp [G]
    exact continuous_projectedHermiteKernel_integrand x y
  obtain ⟨Q, hQ, hQmap, hlim⟩ :=
    tendsto_slab_integral_of_nonzero hN hx hG
  have hscaled := hlim.const_mul (Real.sqrt (2 * Real.pi))
  have hcongr :
      (fun ε : ℝ =>
        Real.sqrt (2 * Real.pi) *
          ((1 / ε) * ∫ θ,
            (if |x ⬝ᵥ θ| ≤ ε then G θ else 0) ∂(sphereLaw (N + 1)))) =ᶠ[
              𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)]
      (fun ε : ℝ =>
        (Real.sqrt (2 * Real.pi) / ε) * ∫ θ,
          (if |x ⬝ᵥ θ| ≤ ε then G θ else 0) ∂(sphereLaw (N + 1))) := by
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    change 0 < ε at hε
    field_simp [ne_of_gt hε]
  refine ⟨Q, hQ, hQmap, ?_⟩
  have hfinal := hscaled.congr' hcongr
  simpa [G, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hfinal

end
end UniqueGames.EldanMoshkovitz
