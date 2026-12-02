import UniqueGames.ConstantRegime.Pinning.CoverCore.FinrankCover
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.ReserveDimension
import UniqueGames.ConstantRegime.Pinning.CoverSeparated.ReserveQuotient

/-!
# Finite generator sets from tensor reserve witnesses

Both the quotient-independence and the invertible-evaluation criteria
give finite generators of the requisite size on every good prefix.
-/

namespace UniqueGames.ConstantRegime.TailNear1CoverCore

open Boolean

noncomputable section

local instance instAddCommGroupTensorReserveCover (dims : List ℕ) : AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorReserveCover (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

/-- Good-prefix reserve sets with quotient-independent survivors yield the local dimension-dependent
generator-cover endpoint. This packages the reserve-set theorem into the current `d = 4` local
cover interface. -/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_reserveSetQuotientLinearIndependent
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (chooseReserve :
      ∀ {n2 n3 n4 : ℕ},
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}) →
          Finset (pairingRestIndex (C := C) (head := head (n2 := n2)) p.1))
    (hys :
      ∀ {n2 n3 n4 : ℕ} (i : Fin C.K),
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4]
            (head (n2 := n2) i)
            (tail (n3 := n3) (n4 := n4) i))
    (hCoreLI :
      ∀ {n2 n3 n4 : ℕ},
        LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hBound :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
          + (chooseReserve p).card
          ≤ M (n2, n3, n4))
    (hQuotLI :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        LinearIndependent F2
          (fun j :
            pairingReserveComplementIndex
              (C := C)
              (head := head (n2 := n2))
              (p := p.1)
              (R := chooseReserve p) =>
            pairingReserveTailQuotientMap
              (C := C)
              (n2 := n2) (n3 := n3) (n4 := n4)
              (head := head (n2 := n2))
              (tail := tail (n3 := n3) (n4 := n4))
              (p := p.1)
              (R := chooseReserve p)
              (tail (n3 := n3) (n4 := n4) j.1.1))) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore :=
  d4PrefixGeneratorFinsetChoiceData_of_sliceIntersection_finrank_le
    (C := C.toTailForcingCore)
    (GoodPrefix := GoodPrefix)
    (hGood := hGood)
    (M := M)
    (hDim := by
      intro n2 n3 n4 p
      exact
        (finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_pairing_of_linearIndependent_of_quotientLinearIndependent
          (C := C)
          (n2 := n2) (n3 := n3) (n4 := n4)
          (p := p.1)
          (head := head (n2 := n2))
          (tail := tail (n3 := n3) (n4 := n4))
          (R := chooseReserve p)
          (hys := fun i => hys i)
          (hCoreLI := hCoreLI)
          (hLI := hQuotLI p)).trans
        (hBound p))

/-- Coordinate invertibility on the non-reserve survivors yields the same local cover endpoint.
This is the concrete coordinate-level version of the reserve-set theorem. -/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairing_reserveSetEvalMatrixIsUnit
    (C : TailNear1CoverCore 4)
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (chooseReserve :
      ∀ {n2 n3 n4 : ℕ},
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}) →
          Finset (pairingRestIndex (C := C) (head := head (n2 := n2)) p.1))
    (chooseCoord :
      ∀ {n2 n3 n4 : ℕ},
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}) →
          pairingReserveComplementIndex
            (C := C)
            (head := head (n2 := n2))
            (p := p.1)
            (R := chooseReserve p) → Idx [n3, n4])
    (hys :
      ∀ {n2 n3 n4 : ℕ} (i : Fin C.K),
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4]
            (head (n2 := n2) i)
            (tail (n3 := n3) (n4 := n4) i))
    (hCoreLI :
      ∀ {n2 n3 n4 : ℕ},
        LinearIndependent F2 (C.ysCore [n2, n3, n4]))
    (hBound :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset (C := C) (head := head (n2 := n2)) p.1).card
          + (chooseReserve p).card
          ≤ M (n2, n3, n4))
    (hDet :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        IsUnit
          (pairingReserveEvalMatrix
            (C := C)
            (n2 := n2) (n3 := n3) (n4 := n4)
            (head := head (n2 := n2))
            (tail := tail (n3 := n3) (n4 := n4))
            (p := p.1)
            (R := chooseReserve p)
            (x := chooseCoord p)).det) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore :=
  d4PrefixGeneratorFinsetChoiceData_of_sliceIntersection_finrank_le
    (C := C.toTailForcingCore)
    (GoodPrefix := GoodPrefix)
    (hGood := hGood)
    (M := M)
    (hDim := by
      intro n2 n3 n4 p
      exact
        (finrank_inter_sliceKer_le_card_pairingKilled_add_card_reserve_of_tensorConcat_pairing_of_linearIndependent_of_evalMatrix_isUnit
          (C := C)
          (n2 := n2) (n3 := n3) (n4 := n4)
          (p := p.1)
          (head := head (n2 := n2))
          (tail := tail (n3 := n3) (n4 := n4))
          (R := chooseReserve p)
          (x := chooseCoord p)
          (hys := fun i => hys i)
          (hCoreLI := hCoreLI)
          (hA := hDet p)).trans
        (hBound p))

end

end UniqueGames.ConstantRegime.TailNear1CoverCore
