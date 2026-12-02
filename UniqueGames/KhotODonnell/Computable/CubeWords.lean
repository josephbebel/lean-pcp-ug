import UniqueGames.KhotODonnell.Computable.Unique
import UniqueGames.KhotODonnell.Computable.KernelNumerator

namespace UniqueGames.KhotODonnell.RamMult

open DKKMS
open scoped BigOperators

/-- The bit of a cube point at a **natural-number** coordinate, `0` past the end.  Blocks are
indexed by `ℕ`, cube points by `Fin R`; this is the translation. -/
def cubeBit {R : ℕ} (x : Boolean.Cube.Ω (Fin R)) (i : ℕ) : ℕ :=
  if h : i < R then bitNat (x ⟨i, h⟩) else 0

/-- The number of coordinates in `[k, R)` at which two cube points differ. -/
def diffCount {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico k R, if cubeBit x i = cubeBit y i then 0 else 1

/-- **The cube point `permCube π` sends to `z`.**  On the machine this is a *gather*: coordinate
`i` reads the cube block at the address the permutation table names. -/
def gatherCube {R : ℕ} (π : Equiv.Perm (Fin R)) (z : Boolean.Cube.Ω (Fin R)) : Boolean.Cube.Ω (Fin R) :=
  fun i => z (π i)

/-- Read a cube word through a permutation table written as unary entries. -/
def gatherCubeWord (R : ℕ) (perm word : List Bool) : List Bool :=
  (List.range R).map fun i => word.getD (unaryVectorEntry perm i) false

theorem gatherCubeWord_encode {R : ℕ} (π : Equiv.Perm (Fin R))
    (x : Boolean.Cube.Ω (Fin R)) :
    gatherCubeWord R (unaryVec (fun i => (π i).val)) (List.ofFn x) =
      List.ofFn (gatherCube π x) := by
  apply List.ext_getElem
  · simp [gatherCubeWord]
  · intro i hi hj
    have hi' : i < R := by simpa [gatherCubeWord] using hi
    simp only [gatherCubeWord, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    rw [show unaryVectorEntry (unaryVec (fun j => (π j).val)) i = (π ⟨i, hi'⟩).val from
      unaryVectorEntry_unaryVec _ ⟨i, hi'⟩]
    exact bitAt_ofFn _ _

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem gatherCubeWord_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R : A → ℕ} {perm word : A → List Bool}
    (hR : ComputableInPolyTime R input encUnary)
    (hperm : ComputableInPolyTime perm input encBits)
    (hword : ComputableInPolyTime word input encBits) :
    ComputableInPolyTime (fun a => gatherCubeWord (R a) (perm a) (word a)) input encBits := by
  have hp := fst input encUnary
  have hi := unaryVectorEntry_computableInPolyTime (hperm.comp hp) (snd input encUnary)
  exact mapToBitsWithInput (f := fun a i => (word a).getD (unaryVectorEntry (perm a) i) false)
    (range.comp hR) (bitsGetDWithInput (hword.comp hp) hi false)

/-- Count disagreements in the first `R` coordinates of two encoded cube points. -/
def cubeWordDistance (R : ℕ) (left right : List Bool) : ℕ :=
  ∑ i ∈ Finset.range R, if left.getD i false = right.getD i false then 0 else 1

theorem cubeWordDistance_encode {R : ℕ} (x y : Boolean.Cube.Ω (Fin R)) :
    cubeWordDistance R (List.ofFn x) (List.ofFn y) = diffCount x y 0 := by
  unfold cubeWordDistance diffCount
  rw [Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  change (if bitAt (List.ofFn x) i = bitAt (List.ofFn y) i then 0 else 1) = _
  rw [show bitAt (List.ofFn x) i = x ⟨i, hi'⟩ from bitAt_ofFn x ⟨i, hi'⟩,
    show bitAt (List.ofFn y) i = y ⟨i, hi'⟩ from bitAt_ofFn y ⟨i, hi'⟩]
  simp only [cubeBit, dite_eq_left hi']
  cases x ⟨i, hi'⟩ <;> cases y ⟨i, hi'⟩ <;> rfl

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem cubeWordDistance_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R : A → ℕ} {left right : A → List Bool}
    (hR : ComputableInPolyTime R input encUnary)
    (hl : ComputableInPolyTime left input encBits)
    (hr : ComputableInPolyTime right input encBits) :
    ComputableInPolyTime (fun a => cubeWordDistance (R a) (left a) (right a)) input encUnary := by
  have hp := fst input encUnary
  have hi := snd input encUnary
  have heq := (bitsGetDWithInput (hl.comp hp) hi false).beq
    (bitsGetDWithInput (hr.comp hp) hi false)
  refine sumRange_computableInPolyTime hR
    (f := fun a i => if (left a).getD i false = (right a).getD i false then 0 else 1) ?_
  apply (heq.ite' (const (encOut := encUnary) 0) (const 1)).of_enc_eq
  intro p
  simp

/-- The kernel numerator from two encoded cube words. -/
def koKernelWordNum (qn qd R : ℕ) (left right : List Bool) : ℕ :=
  koNumOf qn qd R (cubeWordDistance R left right)

theorem koKernelWordNum_encode {R : ℕ} (qn qd : ℕ) (x y : Boolean.Cube.Ω (Fin R)) :
    koKernelWordNum qn qd R (List.ofFn x) (List.ofFn y) =
      koNumOf qn qd R (diffCount x y 0) := by
  rw [koKernelWordNum, cubeWordDistance_encode]

open Turing.MultiTapeTM in
theorem koKernelWordNum_computableInPolyTime {A : Type} {input : A ↪ List Bool}
    {R : A → ℕ} {left right : A → List Bool} (qn qd : ℕ)
    (hR : ComputableInPolyTime R input encUnary)
    (hl : ComputableInPolyTime left input encBits)
    (hr : ComputableInPolyTime right input encBits) :
    ComputableInPolyTime (fun a => koKernelWordNum qn qd (R a) (left a) (right a)) input encNat :=
  koNumOf_computableInPolyTime qn qd hR (cubeWordDistance_computableInPolyTime hR hl hr)

end UniqueGames.KhotODonnell.RamMult
