import Hardness.ThreeLin.Regular.ArithmeticFrontier
import UniqueGames.KMS.HardnessPoly

/-!
# The regular `Gap3Lin` hypothesis of Khot–Minzer–Safra holds for every NP language

The reduction of Khot–Minzer–Safra (KMS), *On Independent Sets, 2-to-2 Games and Grassmann
Graphs*, takes as input regular `Gap3Lin` hardness, stated as
`UniqueGames.KMS.Reduction.RegularGap3LinHardnessPoly` against its own input encoding
`UniqueGames.KMS.ComputationalEncoding.bundledThreeLinInputEncoding` and with predicates that also
require `RegularNonempty`. The Frontier reduction supplies that hypothesis for every Frontier NP
language, yielding 2-to-2 hardness conditional on `GrassmannMain2`.
-/

namespace Hardness.ThreeLin

open Cslib.Complexity Turing.MultiTapeTM

/-- **The KMS regular-source hypothesis holds for every `NP` language**: for `L ∈ NP` there is a
soundness `s` with a polynomial-time map into the KMS source encoding. -/
theorem regularGap3LinHardnessPoly_of_mem_NP {S : Type} {enc : S ↪ List Bool}
    {L : Set S} (hL : L ∈ NP enc) :
    ∃ s : ℝ, UniqueGames.KMS.Reduction.RegularGap3LinHardnessPoly enc (· ∈ L) (· ∉ L) s := by
  obtain ⟨s, hs, hs1, h⟩ := frontierRegularGap3LinHardnessPoly_of_mem_NP hL
  exact ⟨s, by linarith, hs1, h⟩

/-- The `3SAT` instance of the KMS hypothesis. -/
theorem regularGap3LinHardnessPoly_threeSAT :
    ∃ s : ℝ, UniqueGames.KMS.Reduction.RegularGap3LinHardnessPoly encCNF
      (· ∈ ThreeSAT) (· ∉ ThreeSAT) s :=
  regularGap3LinHardnessPoly_of_mem_NP ThreeSAT_npComplete.1

/-- **The KMS 2-to-2 hardness, conditional only on `GrassmannMain2`.**  For every `NP` language the
source promise problem `(· ∈ L, · ∉ L)` reduces in polynomial time to the 2-to-2 game gap problem
`(JDeltaYes ell δ, JDeltaNo ell j δ)`, for every `j ≥ 1`, `δ > 0` and every lower bound `ellMin` on
the exponent.  The regular `Gap3Lin` hardness input of
`UniqueGames.KMS.Reduction.kmsTwoToTwoHardnessPoly_of_regularGap3LinPoly` is supplied by
`regularGap3LinHardnessPoly_of_mem_NP`; the only remaining input is the paper's Grassmann
hypothesis `GrassmannMain2`, which KMS state as a hypothesis and do not prove. -/
theorem kmsTwoToTwoHardnessPoly_of_mem_NP {S : Type} {enc : S ↪ List Bool}
    {L : Set S} (hL : L ∈ NP enc)
    (hMain2 : UniqueGames.KMS.OuterPoints.GrassmannMain2.{0}) (ellMin : ℕ) :
    UniqueGames.KMS.Reduction.KmsTwoToTwoHardnessPoly enc (· ∈ L) (· ∉ L) ellMin := by
  obtain ⟨_, h3⟩ := regularGap3LinHardnessPoly_of_mem_NP hL
  exact UniqueGames.KMS.Reduction.kmsTwoToTwoHardnessPoly_of_regularGap3LinPoly h3 hMain2 ellMin

/-- The `3SAT` instance of `kmsTwoToTwoHardnessPoly_of_mem_NP`. -/
theorem kmsTwoToTwoHardnessPoly_threeSAT
    (hMain2 : UniqueGames.KMS.OuterPoints.GrassmannMain2.{0}) (ellMin : ℕ) :
    UniqueGames.KMS.Reduction.KmsTwoToTwoHardnessPoly encCNF
      (· ∈ ThreeSAT) (· ∉ ThreeSAT) ellMin :=
  kmsTwoToTwoHardnessPoly_of_mem_NP ThreeSAT_npComplete.1 hMain2 ellMin

end Hardness.ThreeLin
