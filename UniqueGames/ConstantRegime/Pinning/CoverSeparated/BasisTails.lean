import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingExactDimension
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingLinearIndependent

/-!
# The span of surviving basis tails

If all tail templates are linearly independent, the surviving subfamily
has zero relation space. The slice kernel then has exactly the dimension
of the span of generators killed by the prefix pairing.
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedBasis (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedBasis (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

theorem pairingRestTail_linearIndependent_of_tail_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hTail : LinearIndependent F2 tail) :
    LinearIndependent F2
      (fun j : {j : Fin C.K // j ∉ pairingKilledFinset (C := C) head p} => tail j.1) := by
  change LinearIndependent F2
    (tail ∘ fun j : {j : Fin C.K // j ∉ pairingKilledFinset (C := C) head p} =>
      (j : Fin C.K))
  exact
    hTail.comp
      (fun j : {j : Fin C.K // j ∉ pairingKilledFinset (C := C) head p} => (j : Fin C.K))
      Subtype.val_injective

/-- Independent tails have no nonzero relation after deleting the killed indices. -/
theorem pairingTailRelationSubmodule_eq_bot_of_tail_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hTail : LinearIndependent F2 tail) :
    pairingTailRelationSubmodule (C := C) head tail p = ⊥ := by
  rw [pairingTailRelationSubmodule, LinearMap.ker_eq_bot]
  exact (pairingRestTail_linearIndependent_of_tail_linearIndependent C p head tail
    hTail).fintypeLinearCombination_injective

theorem inter_sliceKer_le_span_pairingKilled_of_tensorConcat_pairing_of_tail_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hTail : LinearIndependent F2 tail) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p) := by
  exact
    inter_sliceKer_le_span_pairingKilled_of_coreGenerators_of_tensorConcat_pairing_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys
      (pairingRestTail_linearIndependent_of_tail_linearIndependent
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        (p := p) (head := head) (tail := tail) hTail)

/-- Under independence of the core generators and tail templates, the
dimension of the slice kernel is the number of generators killed by the pairing. -/
theorem finrank_inter_sliceKer_eq_card_pairingKilled_of_tensorConcat_pairing_of_linearIndependent_of_tail_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys : ∀ i : Fin C.K,
      C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hTail : LinearIndependent F2 tail) :
    Module.finrank F2
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) =
    (pairingKilledFinset (C := C) head p).card := by
  rw [finrank_inter_sliceKer_eq_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (p := p) (head := head) (tail := tail) hys hCoreLI,
    pairingTailRelationSubmodule_eq_bot_of_tail_linearIndependent C p head tail hTail]
  simp

/-- The corresponding exact cardinality of the binary slice kernel. -/
theorem card_inter_sliceKer_eq_pow_card_pairingKilled_of_tensorConcat_pairing_of_linearIndependent_of_tail_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys : ∀ i : Fin C.K,
      C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hCoreLI : LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hTail : LinearIndependent F2 tail) :
    Nat.card
      ↥(C.toTailForcingCore.Tcore [n2, n3, n4]
        ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p) =
    2 ^ (pairingKilledFinset (C := C) head p).card := by
  rw [card_inter_sliceKer_eq_pow_card_pairingKilled_add_finrank_relations_of_tensorConcat_pairing_of_linearIndependent
    (C := C) (p := p) (head := head) (tail := tail) hys hCoreLI,
    pairingTailRelationSubmodule_eq_bot_of_tail_linearIndependent C p head tail hTail]
  simp

noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_globalTailLinearIndependent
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
    (hCard :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset
          (C := C)
          (head := head (n2 := n2))
          p.1).card ≤ M (n2, n3, n4))
    (hTail :
      ∀ {n3 n4 : ℕ},
        LinearIndependent F2 (tail (n3 := n3) (n4 := n4))) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore := by
  refine
    d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairingKilled_linearIndependent
      (C := C)
      (GoodPrefix := GoodPrefix)
      (hGood := hGood)
      (M := M)
      (head := head)
      (tail := tail)
      (hys := hys)
      (hCard := hCard)
      (hLI := ?_)
  intro n2 n3 n4 p
  exact
    pairingRestTail_linearIndependent_of_tail_linearIndependent
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p.1) (head := head (n2 := n2)) (tail := tail (n3 := n3) (n4 := n4))
      (hTail (n3 := n3) (n4 := n4))

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
