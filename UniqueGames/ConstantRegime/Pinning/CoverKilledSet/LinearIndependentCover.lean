import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Cover
import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.LinearIndependent

/-!
# ConstantRegime: dimension-dependent local span cover from killed sets + linear independence

This file derives the finite-generator-cover statement from the following local `d = 4`
criterion: if, for each good prefix, one can choose a bounded
killed set and prove linear independence of the surviving slice images, then the slice-kernel
intersection is contained in the span of that killed set, hence covered by a bounded family of
core generators.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4KilledLICover (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4KilledLICover (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4KilledLICover (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorD4KilledLICover (dims : List ℕ) :
    DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

namespace TailNear1CoverCore

noncomputable def d4PrefixGeneratorFinsetChoiceData_of_killedSetLinearIndependent
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (chooseKilled :
      ∀ {n2 n3 n4 : ℕ},
        {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)} → Finset (Fin C.K))
    (hCard :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (chooseKilled p).card ≤ M (n2, n3, n4))
    (hKill :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)})
        (i : Fin C.K),
        i ∈ chooseKilled p →
          sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p.1
            (C.ysCore [n2, n3, n4] i) = 0)
    (hLI :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        LinearIndependent F2
          (coreRestFinsetSliceImageFamily
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1 (chooseKilled p))) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore := by
  classical
  refine
    { GoodPrefix := GoodPrefix
      hGood := hGood
      M := M
      chooseSet := ?_
      hCard := ?_
      hChoose := ?_ }
  · intro n2 n3 n4 p
    exact (chooseKilled p).image (C.ysCore [n2, n3, n4])
  · intro n2 n3 n4 p
    exact le_trans (Finset.card_image_le) (hCard p)
  · intro n2 n3 n4 p
    have hinter :
        (C.toTailForcingCore.Tcore [n2, n3, n4]
          ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p.1)
          ≤
        coreKilledSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) (chooseKilled p) :=
      inter_sliceKer_le_span_killed_of_coreGenerators_of_linearIndependent
        (C := C)
        (n2 := n2)
        (n3 := n3)
        (n4 := n4)
        (p := p.1)
        (S := chooseKilled p)
        (hKill := hKill p)
        (hLI := hLI p)
    convert hinter using 1
    · simp [TailNear1CoverCore.Tcore, TailNear1CoverCore.toTailForcingCore,
        TailForcingCore.toTailForcingFamily, TailForcingFamily.extendBaseCases]
    · simp [TailNear1CoverCore.coreKilledSpan, GeneratorSplit.killedSpan, Finset.coe_image]

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
