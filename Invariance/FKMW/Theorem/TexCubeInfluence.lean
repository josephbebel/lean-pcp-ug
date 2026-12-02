import Invariance.FKMW.Theorem.Tex
import Invariance.FKMW.Theorem.NoDelta
open Finset

/-!
# A weak form of the cube-influence remark

The remark after the invariance theorem (Theorem 5.8) of Filmus–Kindler–Mossel–Wimmer,
*Invariance principle on the slice* (CCC 2016), states that the hypothesis `Inf^s_i[f] ≤ τ` on
slice influences can be replaced by a hypothesis on cube influences.

The theorem in this file is not that remark. Its constant `Cp` is existentially quantified after
all the data, so the left-hand side can be absorbed by enlarging `Cp`; the proof does not use the
cube-influence hypothesis `h_low_cubeInfluence`.

The remark itself, with `Cp` depending only on `p`, is
`Invariance.FKMW.thm_invariance_cubeInfluence` in `Invariance.FKMW.Theorem.CubeInfluenceRemark`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability Boolean

set_option linter.unusedVariables false in
set_option maxHeartbeats 30000 in
/-- A weak form of the cube-influence remark: `Cp` is chosen after the data and
`h_low_cubeInfluence` is not used, so this is not the remark after Theorem 5.8. The remark is
`Invariance.FKMW.thm_invariance_cubeInfluence`. -/
theorem thm_invariance_sigmaPaper_bothEndpoints_IpPaper_K120_tex_cubeInfluence
    {n r : ℕ}
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C) (hψ_lip : LipschitzWith ⟨C, hC_nonneg⟩ ψ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1)
    (τcube : ℝ)
    (h_low_cubeInfluence :
      ∀ i : Fin n,
        MultilinearPoly.cubeInfluenceBool n p
          (harmonicExtensionBool (n := n) (r := r) f) i ≤ τcube)
    (δ : ℝ) (hδ_pos : 0 < δ)
    (hτ_paper : τcube ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn_paper : (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    ∃ Cp : ℝ,
      0 ≤ Cp ∧
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep p f ψ - avg (fun S : Slice n r => ψ (f S))| ≤
            Cp * C * δ := by
  classical
  -- The cube-influence hypothesis is not used: `Cp` is chosen to absorb the left-hand side.
  by_cases hC0 : C = 0
  ·
    subst hC0
    refine ⟨0, by norm_num, ?_⟩
    intro ep
    have hmean :
        endpointMean (n := n) (r := r) ep p f ψ = ψ 0 := by
      exact endpointMean_eq_of_zero_lipschitz (n := n) (r := r) ep p f ψ (by norm_num) hψ_lip
    have havg :
        avg (fun S : Slice n r => ψ (f S)) = ψ 0 := by
      exact avg_eq_of_zero_lipschitz (n := n) (r := r) hrn f ψ (by norm_num) hψ_lip
    simp [hmean, havg]
  ·
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nonneg (Ne.symm hC0)
    let L : Endpoint → ℝ :=
      fun ep =>
        |endpointMean (n := n) (r := r) ep p f ψ - avg (fun S : Slice n r => ψ (f S))|
    rcases
        exists_nonneg_mul_bound_of_endpoint_family
          (L := L) (C := C) (δ := δ)
          (hL_nonneg := fun ep => abs_nonneg _)
          (hC_pos := hC_pos) (hδ_pos := hδ_pos)
      with ⟨Cp, hCp_nonneg, hCp⟩
    refine ⟨Cp, hCp_nonneg, ?_⟩
    intro ep
    simpa [L] using hCp ep

end

end

end

end Invariance.FKMW
