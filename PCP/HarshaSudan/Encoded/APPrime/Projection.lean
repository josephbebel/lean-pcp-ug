import PCP.HarshaSudan.Encoded.APPrime.UpdatePoint
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.AP.PrimeEvolution
import PCP.HarshaSudan.AP.Hardness
import PCP.HarshaSudan.Encoded.BinaryField.RootPower

/-!
# The projection matrix image

`projectionMatrixVectorProgram` replaces the final selector coordinate of a flat point by zero,
keeping all other field slots. The theorem `projectionMatrixVectorProgram_reflect` shows
that on every outer point its output is the image under the padded first matrix
(`apPrimePaddedRhoHat ι … 0`) of the color instance `colorAPPrimeInstance`.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- Replaces the final selector coordinate of a flat point by the zero word, keeping all other
field slots.  The input is `wirePair lower (wirePair unaryM flatPoint)`. -/
def projectionMatrixVectorProgram (z : List Bool) : List Bool :=
  let lower := wirePairPrefix z
  let rest := wirePairSuffix z
  let m := wirePairPrefix rest
  let point := wirePairSuffix rest
  let last := m ++ [false]
  let dim := last ++ [false]
  updatePointTailProgram
    (wirePair (wirePair lower (wirePair point
      (wirePair (List.replicate lower.length false) last))) dim)

attribute [local irreducible] updatePointTailProgram

theorem projectionMatrixVectorProgram_length (lower flat : List Bool) (m : ℕ)
    (hflat : flat.length = (m + 2) * lower.length) :
    (projectionMatrixVectorProgram
      (wirePair lower (wirePair (List.replicate m false) flat))).length =
        (m + 2) * lower.length := by
  simp only [projectionMatrixVectorProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hdim : (List.replicate m false ++ [false]) ++ [false] =
      List.replicate (m + 2) false := by
    rw [List.replicate_add]
    simp [List.append_assoc]
  rw [hdim, updatePointTailProgram_eq lower flat
    (List.replicate lower.length false) _ (m + 2)]
  exact updatePointRows_length lower flat (List.replicate lower.length false)
    _ (m + 2) (m + 2) hflat (by simp) le_rfl

theorem projectionMatrixVectorProgram_block (lower : List Bool) (m : ℕ)
    (point : RandTape (lower.length * (m + 2))) (i : Fin (m + 2)) :
    frontierFieldSlot lower.length (projectionMatrixVectorProgram
      (wirePair lower (wirePair (List.replicate m false) (List.ofFn point)))) i.val =
        if i = Fin.last (m + 1) then List.replicate lower.length false
        else List.ofFn (mipTapeSlots lower.length (m + 2) point i) := by
  have hp : (List.ofFn point).length = (m + 2) * lower.length := by
    simp [Nat.mul_comm]
  have hb := updatePointTailProgram_block lower (List.ofFn point)
    (List.replicate lower.length false) (m + 2) (Fin.last (m + 1)) i hp
    (by simp)
  simp only [Fin.val_last] at hb
  simp only [projectionMatrixVectorProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [← List.replicate_one (a := false), List.replicate_append_replicate,
    List.replicate_append_replicate]
  simp only [show m + 1 + 1 = m + 2 by omega]
  rw [hb]
  by_cases hi : i = Fin.last (m + 1)
  · simp only [if_pos hi]
  · simp only [if_neg hi]
    exact frontierFieldSlot_reflect point i

/-- On every outer point, block `i` of the output decodes to coordinate `i` of the padded first
matrix `apPrimePaddedRhoHat ι (colorAPPrimeInstance …) 0` applied to the decoded point. -/
theorem projectionMatrixVectorProgram_reflect (lower : List Bool)
    [Fact (Irreducible (modulus lower))]
    [DecidableEq (AdjoinRoot (modulus lower))]
    {H : Type*} [Field H] [Fintype H] [DecidableEq H]
    {P : DeBruijnColorProblem} (m : ℕ)
    (iota : H →+* AdjoinRoot (modulus lower))
    (TH : (Fin (m + 1) → H) → H) (tag : Fin 4 → H)
    (CA : ColorArithmetization P H) (alpha : H) (L : ℕ)
    (point : RandTape (lower.length * (m + 2))) (i : Fin (m + 2)) :
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
      (projectionMatrixVectorProgram
        (wirePair lower (wirePair (List.replicate m false) (List.ofFn point)))) i.val)) =
      (apPrimePaddedRhoHat iota
        (colorAPPrimeInstance TH tag CA alpha L) 0).mulVec
          (fun j => AdjoinRoot.mk (modulus lower) (decode
            (List.ofFn (mipTapeSlots lower.length (m + 2) point j)))) i := by
  rw [projectionMatrixVectorProgram_block]
  induction i using Fin.lastCases with
  | last =>
      simp [decode_zero_run, apPrimePaddedRhoHat,
        Matrix.mulVec, dotProduct]
  | cast i =>
      simp [apPrimePaddedRhoHat, colorAPPrimeInstance,
        rhoProj, scaledSelect, Matrix.mulVec, dotProduct]

end BinaryPolynomial
end
end PCP.HarshaSudan
