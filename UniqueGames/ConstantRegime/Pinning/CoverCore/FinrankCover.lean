import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.Cover
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingRelations
import Mathlib.FieldTheory.Finiteness

/-!
# Finite generators for a slice intersection

Choose a basis of the intersection itself. The basis cardinality is
exactly its dimension, so any uniform dimension bound gives a uniform
bound on the size of the generator set.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4FinrankCover (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4FinrankCover (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4FinrankCover (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instFiniteDimensionalTensorD4FinrankCover (dims : List ℕ) :
    @FiniteDimensional F2 (Tensor dims) inferInstance
      (instAddCommGroupTensorD4FinrankCover dims)
      (instModuleTensorD4FinrankCover dims) := by
  delta Tensor
  infer_instance

namespace TailNear1CoverCore

/-- A finrank bound on each good-prefix slice intersection yields the local dimension-dependent
generator-cover endpoint by choosing a basis of the intersection itself. -/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_sliceIntersection_finrank_le
    (C : TailForcingCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (hDim :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        Module.finrank F2
          ↥(d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p.1)
        ≤ M (n2, n3, n4)) :
    D4PrefixGeneratorFinsetChoiceData C := by
  classical
  have existsSet {n2 n3 n4 : ℕ} (p : Tensor [n2]) :
      ∃ s : Finset (Tensor [n2, n3, n4]),
        s.card = Module.finrank F2
          (d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p) ∧
        Submodule.span F2 (s : Set (Tensor [n2, n3, n4])) =
          d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p := by
    let S := d4SliceIntersection (C := C) (n2 := n2) (n3 := n3) (n4 := n4) p
    obtain ⟨s, _, hs, hspan, _⟩ :=
      Submodule.exists_finset_span_eq_linearIndepOn F2 (S : Set (Tensor [n2, n3, n4]))
    have hS : Submodule.span F2 (S : Set (Tensor [n2, n3, n4])) = S := Submodule.span_eq S
    have hfin := congrArg
      (fun T : Submodule F2 (Tensor [n2, n3, n4]) => Module.finrank F2 T) hS
    exact ⟨s, hs.trans hfin, hspan.trans hS⟩
  refine ⟨GoodPrefix, hGood, M, fun {n2 n3 n4} p =>
      (existsSet (n3 := n3) (n4 := n4) p.1).choose, ?_, ?_⟩
  · intro n2 n3 n4 p
    exact ((existsSet (n3 := n3) (n4 := n4) p.1).choose_spec.1).le.trans (hDim p)
  · intro n2 n3 n4 p
    exact ((existsSet (n3 := n3) (n4 := n4) p.1).choose_spec.2).ge

/-- Separated generators reduce the local cover problem to bounding the zero-pairing set plus the
dimension of the surviving tail relation space. -/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_finrank_relations
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ {n2 n3 n4 : ℕ} (i : Fin C.K),
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4]
            (head (n2 := n2) i)
            (tail (n3 := n3) (n4 := n4) i))
    (hBound :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
          +
        Module.finrank F2
          ↥(pairingTailRelationSubmodule
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
            (head := head (n2 := n2))
            (tail := tail (n3 := n3) (n4 := n4))
            p.1)
          ≤ M (n2, n3, n4)) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore :=
  d4PrefixGeneratorFinsetChoiceData_of_sliceIntersection_finrank_le
    (C := C.toTailForcingCore)
    (GoodPrefix := GoodPrefix)
    (hGood := hGood)
    (M := M)
    (hDim := by
      intro n2 n3 n4 p
      exact
        (finrank_inter_sliceKer_le_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          (p := p.1)
          (head := head (n2 := n2))
          (tail := tail (n3 := n3) (n4 := n4))
          (hys := fun i => hys i)).trans
        (hBound p))

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
