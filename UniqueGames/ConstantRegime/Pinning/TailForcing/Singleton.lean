import UniqueGames.ConstantRegime.Pinning.RankOne.PureBiasOne
import UniqueGames.ConstantRegime.Pinning.TailForcing.Interface

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# ConstantRegime: tail forcing for a single factor (axiom-free)

For `dims = [n]`, the rank-one distribution is uniform, hence

`pureBias [n] s = if s = 0 then 1 else 0`.

In particular, any lower bound `pureBias [n] s ≥ 1 - ε0` with `ε0 < 1` forces `s = 0`, so the
forcing submodule can be taken to be `⊥`.
-/

namespace UniqueGames.ConstantRegime

noncomputable section

section

variable (n : ℕ)

noncomputable def tailForcingParams_singleton_of_eps (ε0 : ℝ) (hε0 : 0 < ε0) (hε0' : ε0 < 1) :
    TailForcingParams ([n] : List ℕ) where
  ε0 := ε0
  T := ⊥
  hε0 := hε0
  mem_of_high_bias := by
    intro s hs
    -- Show `s = 0`, hence `s ∈ ⊥`.
    by_cases hsz : s = 0
    · subst hsz
      simp
    ·
      have hpos : 0 < 1 - ε0 := by linarith
      have hpb : pureBias ([n] : List ℕ) s = 0 := by
        simp [pureBias_one_eq (n := n), hsz]
      have hle : 1 - ε0 ≤ 0 := by
        have : (0 : ℝ) ≥ 1 - ε0 := by simpa [hpb] using hs
        linarith
      have : False := (not_le_of_gt hpos) hle
      exact False.elim this

noncomputable def tailForcingParams_singleton : TailForcingParams ([n] : List ℕ) :=
  tailForcingParams_singleton_of_eps (n := n) ((1 : ℝ) / 2) (by norm_num) (by norm_num)

end

end

end UniqueGames.ConstantRegime
