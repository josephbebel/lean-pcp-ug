import UniqueGames.ConstantRegime.Pinning.CoverSeparated.PairingExactDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Reserve sets for separated tail generators
-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedReserve (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedReserve (dims : List ℕ) :
    Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instAddCommGroupTensorTripleD4SeparatedReserve (n2 n3 n4 : ℕ) :
    AddCommGroup (Tensor [n2, n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n2, n3, n4])

local instance instModuleTensorTripleD4SeparatedReserve (n2 n3 n4 : ℕ) :
    Module F2 (Tensor [n2, n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n2, n3, n4])

local instance instAddCommGroupTensorTailD4SeparatedReserve (n3 n4 : ℕ) :
    AddCommGroup (Tensor [n3, n4]) :=
  UniqueGames.instAddCommGroupTensor (dims := [n3, n4])

local instance instModuleTensorTailD4SeparatedReserve (n3 n4 : ℕ) :
    Module F2 (Tensor [n3, n4]) :=
  UniqueGames.instModuleTensor (dims := [n3, n4])

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

abbrev pairingReserveIndex
    {n2 : ℕ}
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p)) :=
  {j : pairingRestIndex (C := C) head p // j ∈ R}

abbrev pairingReserveComplementIndex
    {n2 : ℕ}
    (head : Fin C.K → Tensor [n2]) (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p)) :=
  {j : pairingRestIndex (C := C) head p // j ∉ R}

noncomputable def pairingReserveTailSpan
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p)) :
    Submodule F2 (Tensor [n3, n4]) :=
  Submodule.span F2
    (Set.range fun j : pairingReserveIndex (C := C) head p R => tail j.1.1)

noncomputable def pairingReserveTailQuotientMap
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p)) :=
  letI : AddCommGroup (Tensor [n3, n4]) :=
    instAddCommGroupTensorTailD4SeparatedReserve n3 n4
  letI : Module F2 (Tensor [n3, n4]) :=
    instModuleTensorTailD4SeparatedReserve n3 n4
  @Submodule.mkQ F2 (Tensor [n3, n4]) _
    (instAddCommGroupTensorTailD4SeparatedReserve n3 n4)
    (instModuleTensorTailD4SeparatedReserve n3 n4)
    (pairingReserveTailSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p R)

noncomputable def pairingRelationReserveProjection
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p)) :
    pairingTailRelationSubmodule
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p
      →ₗ[F2]
    (pairingReserveIndex (C := C) head p R → F2) where
  toFun c j := c.1 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def pairingReserveEvalMatrix
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4]) :
    Matrix
      (pairingReserveComplementIndex (C := C) head p R)
      (pairingReserveComplementIndex (C := C) head p R)
      F2 :=
  fun r s => tail s.1.1 (x r)

theorem reserveTail_mem_pairingReserveTailSpan
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p))
    (j : pairingReserveIndex (C := C) head p R) :
    tail j.1.1 ∈ pairingReserveTailSpan (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p R := by
  exact Submodule.subset_span ⟨j, rfl⟩

theorem pairingReserveEvalMatrix_eq_one_of_uniqueWitnessCoords
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4])
    (hWitness :
      ∀ j k : pairingReserveComplementIndex (C := C) head p R,
        tail k.1.1 (x j) = if j = k then 1 else 0) :
    pairingReserveEvalMatrix
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p R x = 1 := by
  ext j k
  rw [pairingReserveEvalMatrix, hWitness]
  rw [Matrix.one_apply]

theorem pairingReserveEvalMatrix_blockTriangular_of_unitriangularWitness
    {n2 n3 n4 : ℕ}
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (p : Tensor [n2])
    (R : Finset (pairingRestIndex (C := C) head p))
    (x : pairingReserveComplementIndex (C := C) head p R → Idx [n3, n4])
    (hTri :
      ∀ j k : pairingReserveComplementIndex (C := C) head p R,
        k.1.1 < j.1.1 → tail k.1.1 (x j) = 0) :
    (pairingReserveEvalMatrix
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4) head tail p R x).BlockTriangular id := by
  intro j k hjk
  exact hTri j k hjk

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
