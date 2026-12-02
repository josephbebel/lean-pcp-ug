import UniqueGames.ConstantRegime.Reductions.FixedAlphabetUGC
import UniqueGames.ConstantRegime.DHKBridge.Supported.SingleInstanceOutput

/-!
# Derandomized affine outer-check definitions
-/

namespace UniqueGames.ConstantRegime
namespace SupportedAffineOuterCompiler

open ConstantRegime.SupportedSingleInstanceOutput

noncomputable section

universe u v w

variable {Source : Type w} {IsYes : Source → Prop}

/-- **Parameter closure (note §18.1).** If each of `χ`, `s_List`, `4δ` is at most `1/16`, the final
budget `χ + s_List + 4δ ≤ 1/4` holds. -/
theorem supported_budget_closure {χ sList δ : ℝ}
    (hχ : χ ≤ 1 / 16) (hs : sList ≤ 1 / 16) (hδ : 4 * δ ≤ 1 / 16) :
    χ + sList + 4 * δ ≤ 1 / 4 := by linarith

/-- The old exact-cover route's provisional scalar base soundness at `K = 0`.

The pure inequality remains valid, but no live DHK producer currently realizes this parameter
choice: the exact-cover per-instance interface that used it has been retired. -/
def supportedBaseSoundness : ℝ :=
  1 - 3 * mixedGrassmannChosenProjectionWeight 0 / 16

theorem supportedBaseSoundness_lt_one : supportedBaseSoundness < 1 :=
  mixedGrassmannChosenSoundness_lt_one (K := 0) le_rfl

end

end SupportedAffineOuterCompiler
end UniqueGames.ConstantRegime
