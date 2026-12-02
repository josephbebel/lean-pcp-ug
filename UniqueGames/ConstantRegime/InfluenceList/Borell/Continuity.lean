import UniqueGames.InfluenceList.CrossBorellMeanError
import Gaussian.Borell.J.Lipschitz

/-!
# UniqueGames.ConstantRegime.InfluenceList.Borell.Continuity

Positive-radius mean-continuity input for the q-ary Gaussian Borell benchmark.

The replacement theorems in the long-code product route naturally produce Gaussian
fibers whose means are close to, but not exactly, `1 / q`.  The local analytic
contracts consume this through `BorellGammaMeanNeighborhoodBound`; this file
derives that bound from the existing Lipschitz control of `borelGamma`.
-/

namespace UniqueGames.ConstantRegime
open Gaussian

noncomputable section

/--
For `0 < rho < 1`, every positive Borell-error allowance admits a positive
mean-neighborhood radius around `1 / q`.
-/
theorem exists_borellGammaMeanNeighborhoodBound
    (q : ℕ) [NeZero q] {rho eta : ℝ}
    (hrho : 0 < rho ∧ rho < 1) (heta : 0 < eta) :
    ∃ δ : ℝ, 0 < δ ∧ BorellGammaMeanNeighborhoodBound q rho δ eta := by
  rcases Gaussian.borelGamma_lipschitz rho hrho with
    ⟨K, hK_pos, hK_lip⟩
  refine ⟨eta / K, div_pos heta hK_pos, ?_⟩
  intro μ hμ
  have hdiff :
      |borelGamma rho μ - borelGamma rho (1 / q)| ≤ eta := by
    calc
      |borelGamma rho μ - borelGamma rho (1 / q)|
          ≤ K * |μ - 1 / q| := hK_lip μ (1 / q)
      _ ≤ K * (eta / K) :=
          mul_le_mul_of_nonneg_left hμ (le_of_lt hK_pos)
      _ = eta := by
          field_simp [ne_of_gt hK_pos]
  have hupper := (abs_sub_le_iff.mp hdiff).1
  linarith

/--
Version with the `eps / q` allowance used by the product-invariance contracts.
-/
theorem exists_borellGammaMeanNeighborhoodBound_div_q
    (q : ℕ) [NeZero q] {rho eps : ℝ}
    (hrho : 0 < rho ∧ rho < 1) (heps : 0 < eps) :
    ∃ δ : ℝ, 0 < δ ∧
      BorellGammaMeanNeighborhoodBound q rho δ (eps / q) := by
  have hq_pos : (0 : ℝ) < q := by
    exact_mod_cast Nat.pos_of_neZero q
  exact exists_borellGammaMeanNeighborhoodBound
    q hrho (div_pos heps hq_pos)

end

end UniqueGames.ConstantRegime
