import Hardness.BhangaleKhot.Emitter.Defs
import UniqueGames.DKKMS.Reduction.FoldedGame

/-!
# Parameter conditions of the folded-game emitter, and the folded game at those parameters

`Good Pa` collects the conditions on the emitter's parameters `Pa = (k, e, bn, bd)`
(`k ≥ 13`, `ℓ + 2 < k` with `ℓ = e + 1`, and `0 < β ≤ 1` with `β = bn / bd`), and derives from
them the hypotheses of the folded game of Dinur–Khot–Kindler–Minzer–Safra. `G Pa hP I hne` is
that folded game `ThreeLin.foldedGame` of the instance `I`.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.FE

open UniqueGames.DKKMS UniqueGames.DKKMS.ThreeLin

/-- The parameter conditions: `k ≥ 13`, `ℓ + 2 < k` (`ℓ = e + 1`), `0 < β = bn/bd ≤ 1`. -/
structure Good (Pa : Params) : Prop where
  hk : 13 ≤ Pa.k
  hlk : Pa.e + 3 < Pa.k
  hbn : 0 < Pa.bn
  hbd : Pa.bn ≤ Pa.bd

/-- `β = bn / bd`. -/
def βof (Pa : Params) : ℝ := (Pa.bn : ℝ) / Pa.bd

namespace Good

variable {Pa : Params} (hP : Good Pa)
include hP

theorem bd_pos : 0 < Pa.bd := lt_of_lt_of_le hP.hbn hP.hbd

theorem h0 : 0 ≤ βof Pa := by unfold βof; positivity

theorem hpos : 0 < βof Pa := by
  have := hP.hbn
  have := hP.bd_pos
  unfold βof
  positivity

theorem h1 : βof Pa ≤ 1 := by
  unfold βof
  rw [div_le_one (by exact_mod_cast hP.bd_pos)]
  exact_mod_cast hP.hbd

theorem hell : Pa.e + 1 ≤ Pa.k := by have := hP.hlk; omega

theorem hlk' : Pa.e + 1 + 2 < Pa.k := by have := hP.hlk; omega

end Good

/-- The folded game `ThreeLin.foldedGame` of `I` at the emitter's parameters: tuple length `k`,
dimension `ℓ = e + 1` and `β = bn / bd`. -/
abbrev G (Pa : Params) (hP : Good Pa) (I : BundledThreeLin)
    (hne : (legitTuples I.inst Pa.k).Nonempty) :=
  foldedGame (ell := Pa.e + 1) (k := Pa.k) I.regular.thin (βof Pa) hP.h0 hP.h1 hne hP.hell hP.hlk'

theorem Good.k_pos {Pa : Params} (hP : Good Pa) : 0 < Pa.k := by have := hP.hk; omega

end Hardness.BhangaleKhot.Poly.FE
