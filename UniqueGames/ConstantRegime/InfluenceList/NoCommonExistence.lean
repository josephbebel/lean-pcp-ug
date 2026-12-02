import UniqueGames.InfluenceList.BorellMargin

/-!
# UniqueGames.ConstantRegime.InfluenceList.NoCommonExistence

Existential no-common-influence theorem surface for the long-code
influence-list route.

The fixed-parameter downstream code already consumes
`TwoFunctionNoCommonInfluenceInvarianceQary q rho fiberBound L theta`.  The
paper-style analytic theorem is stronger in a different direction: for every
local error it supplies some degree cutoff and threshold.  This file packages
that theorem shape and derives local and folded-verifier consequences.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/--
Paper-style two-function no-common-influence theorem surface.

For every local error `eps`, the theorem supplies a degree cutoff `L` and
influence threshold `theta`, then proves the per-fiber Borell benchmark bound.
-/
def TwoFunctionNoCommonInfluenceInvarianceExistsQary
    (q : ℕ) [NeZero q] (ρ : ℝ) : Prop :=
  ∀ {eps : ℝ}, 0 < eps →
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        TwoFunctionNoCommonInfluenceInvarianceQary q ρ
          (longCodeBorellFiberBenchmark q ρ eps) L θ

/--
The existential no-common theorem supplies a thresholded local list theorem for
the paper-facing Borell benchmark.
-/
theorem exists_influenceListLocalSoundness_of_twoFunctionNoCommonExistence
    {q : ℕ} [NeZero q] {ρ eps : ℝ}
    (H : TwoFunctionNoCommonInfluenceInvarianceExistsQary q ρ)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (heps : 0 < eps) :
    ∃ L : ℕ, ∃ θ : ℝ,
      0 < θ ∧
        LongCodeInfluenceListLocalSoundness q ρ
          (longCodeBorellPartitionBenchmark q ρ eps) L θ := by
  rcases H heps with ⟨L, θ, hθ, hanalytic⟩
  refine ⟨L, θ, hθ, ?_⟩
  exact influenceListLocalSoundness_of_twoFunction_borellBenchmark
    (q := q) (ρ := ρ) (ε := eps) (θ := θ) (L := L)
    hanalytic hρ

section
open Gaussian

variable {R : ℕ} [NeZero R] (G : PermutationOuter R)

/--
Final folded-verifier YES/NO theorem from the existential no-common-influence
analytic theorem, with `gamma` chosen to be the actual Borell partition margin.
-/
theorem _root_.UniqueGames.PermutationOuter.exists_degree_threshold_gapBounds_of_twoFunctionNoCommon_actualMargin
    {q : ℕ} [NeZero q]
    {α epsLocal ν epsOut epsFinal : ℝ}
    (H :
      TwoFunctionNoCommonInfluenceInvarianceExistsQary q
        (longCodeRhoOfAlpha α))
    (hq : 2 ≤ q)
    (hα : 0 < α ∧ α < 1)
    (hepsLocal_pos : 0 < epsLocal)
    (hepsLocal_lt_gap :
      epsLocal < 1 - (q : ℝ) *
        borelGamma (longCodeRhoOfAlpha α) (1 / q))
    (hOuterComplete : ∃ lab : G.V → Fin R, 1 - epsOut ≤ G.value lab)
    (hepsOut : 0 ≤ epsOut)
    (hCompleteBudget : epsOut + α * (1 - 1 / q) ≤ epsFinal)
    (hν_nonneg : 0 ≤ ν)
    (hν :
      ν ≤ longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal / 2) :
    0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal ∧
      ∃ Ldeg : ℕ, ∃ θ : ℝ,
        0 < θ ∧
          ∀ {N : ℕ},
            G.ListSound N ν →
            ((Ldeg : ℝ) * (1 - 1 / q)) / θ ≤ (N : ℝ) →
              (∃ F : G.FoldedProofFamily q,
                  1 - epsFinal ≤
                    G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F) ∧
                (∀ F : G.FoldedProofFamily q,
                  G.foldedInnerValue (q := q) (longCodeRhoOfAlpha α) F
                    ≤
                  1 - longCodeBorellPartitionMargin q
                    (longCodeRhoOfAlpha α) epsLocal / 2) := by
  rcases H hepsLocal_pos with ⟨Ldeg, θ, hθ, hanalytic⟩
  have hmargin_pos :
      0 < longCodeBorellPartitionMargin q (longCodeRhoOfAlpha α) epsLocal :=
    longCodeBorellPartitionMargin_rhoOfAlpha_pos q hq hα hepsLocal_lt_gap
  refine ⟨hmargin_pos, Ldeg, θ, hθ, ?_⟩
  intro N hListSound hN
  have hres :=
    G.gapBounds_of_twoFunction_borellBenchmark_actualMargin
      (q := q) (α := α) (epsLocal := epsLocal) (θ := θ)
      (ν := ν) (epsOut := epsOut) (epsFinal := epsFinal)
      (Ldeg := Ldeg) (N := N)
      hanalytic hq hα hListSound hOuterComplete hepsOut
      hCompleteBudget hθ hN (le_of_lt hepsLocal_pos)
      hepsLocal_lt_gap hν_nonneg hν
  exact hres.2

end

end

end UniqueGames.ConstantRegime
