import Grassmann.DegreeOne.Polar.RankThree.WitnessBlocks

/-!
# Finite verification of the rank-three witness blocks

The blocks are checked in groups of eight so the kernel can release each
computation before proceeding to the next group.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

def blockIndex (b : ℕ) (j : Fin 8) : Fin 512 := Fin.ofNat 512 (8 * b + j.1)

set_option maxRecDepth 16384 in
lemma checkedBlock0 : ∀ j : Fin 8, verifyBlock (blockIndex 0 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock1 : ∀ j : Fin 8, verifyBlock (blockIndex 1 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock2 : ∀ j : Fin 8, verifyBlock (blockIndex 2 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock3 : ∀ j : Fin 8, verifyBlock (blockIndex 3 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock4 : ∀ j : Fin 8, verifyBlock (blockIndex 4 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock5 : ∀ j : Fin 8, verifyBlock (blockIndex 5 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock6 : ∀ j : Fin 8, verifyBlock (blockIndex 6 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock7 : ∀ j : Fin 8, verifyBlock (blockIndex 7 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock8 : ∀ j : Fin 8, verifyBlock (blockIndex 8 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock9 : ∀ j : Fin 8, verifyBlock (blockIndex 9 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock10 : ∀ j : Fin 8, verifyBlock (blockIndex 10 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock11 : ∀ j : Fin 8, verifyBlock (blockIndex 11 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock12 : ∀ j : Fin 8, verifyBlock (blockIndex 12 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock13 : ∀ j : Fin 8, verifyBlock (blockIndex 13 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock14 : ∀ j : Fin 8, verifyBlock (blockIndex 14 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock15 : ∀ j : Fin 8, verifyBlock (blockIndex 15 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock16 : ∀ j : Fin 8, verifyBlock (blockIndex 16 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock17 : ∀ j : Fin 8, verifyBlock (blockIndex 17 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock18 : ∀ j : Fin 8, verifyBlock (blockIndex 18 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock19 : ∀ j : Fin 8, verifyBlock (blockIndex 19 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock20 : ∀ j : Fin 8, verifyBlock (blockIndex 20 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock21 : ∀ j : Fin 8, verifyBlock (blockIndex 21 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock22 : ∀ j : Fin 8, verifyBlock (blockIndex 22 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock23 : ∀ j : Fin 8, verifyBlock (blockIndex 23 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock24 : ∀ j : Fin 8, verifyBlock (blockIndex 24 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock25 : ∀ j : Fin 8, verifyBlock (blockIndex 25 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock26 : ∀ j : Fin 8, verifyBlock (blockIndex 26 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock27 : ∀ j : Fin 8, verifyBlock (blockIndex 27 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock28 : ∀ j : Fin 8, verifyBlock (blockIndex 28 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock29 : ∀ j : Fin 8, verifyBlock (blockIndex 29 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock30 : ∀ j : Fin 8, verifyBlock (blockIndex 30 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock31 : ∀ j : Fin 8, verifyBlock (blockIndex 31 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock32 : ∀ j : Fin 8, verifyBlock (blockIndex 32 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock33 : ∀ j : Fin 8, verifyBlock (blockIndex 33 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock34 : ∀ j : Fin 8, verifyBlock (blockIndex 34 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock35 : ∀ j : Fin 8, verifyBlock (blockIndex 35 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock36 : ∀ j : Fin 8, verifyBlock (blockIndex 36 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock37 : ∀ j : Fin 8, verifyBlock (blockIndex 37 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock38 : ∀ j : Fin 8, verifyBlock (blockIndex 38 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock39 : ∀ j : Fin 8, verifyBlock (blockIndex 39 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock40 : ∀ j : Fin 8, verifyBlock (blockIndex 40 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock41 : ∀ j : Fin 8, verifyBlock (blockIndex 41 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock42 : ∀ j : Fin 8, verifyBlock (blockIndex 42 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock43 : ∀ j : Fin 8, verifyBlock (blockIndex 43 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock44 : ∀ j : Fin 8, verifyBlock (blockIndex 44 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock45 : ∀ j : Fin 8, verifyBlock (blockIndex 45 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock46 : ∀ j : Fin 8, verifyBlock (blockIndex 46 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock47 : ∀ j : Fin 8, verifyBlock (blockIndex 47 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock48 : ∀ j : Fin 8, verifyBlock (blockIndex 48 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock49 : ∀ j : Fin 8, verifyBlock (blockIndex 49 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock50 : ∀ j : Fin 8, verifyBlock (blockIndex 50 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock51 : ∀ j : Fin 8, verifyBlock (blockIndex 51 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock52 : ∀ j : Fin 8, verifyBlock (blockIndex 52 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock53 : ∀ j : Fin 8, verifyBlock (blockIndex 53 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock54 : ∀ j : Fin 8, verifyBlock (blockIndex 54 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock55 : ∀ j : Fin 8, verifyBlock (blockIndex 55 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock56 : ∀ j : Fin 8, verifyBlock (blockIndex 56 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock57 : ∀ j : Fin 8, verifyBlock (blockIndex 57 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock58 : ∀ j : Fin 8, verifyBlock (blockIndex 58 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock59 : ∀ j : Fin 8, verifyBlock (blockIndex 59 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock60 : ∀ j : Fin 8, verifyBlock (blockIndex 60 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock61 : ∀ j : Fin 8, verifyBlock (blockIndex 61 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock62 : ∀ j : Fin 8, verifyBlock (blockIndex 62 j) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
lemma checkedBlock63 : ∀ j : Fin 8, verifyBlock (blockIndex 63 j) = true := by
  decide +kernel

lemma checkedBlock (b : Fin 64) (j : Fin 8) : blockClaim (blockIndex b.1 j) := by
  apply blockClaim_of_verifyBlock
  fin_cases b
  · exact checkedBlock0 j
  · exact checkedBlock1 j
  · exact checkedBlock2 j
  · exact checkedBlock3 j
  · exact checkedBlock4 j
  · exact checkedBlock5 j
  · exact checkedBlock6 j
  · exact checkedBlock7 j
  · exact checkedBlock8 j
  · exact checkedBlock9 j
  · exact checkedBlock10 j
  · exact checkedBlock11 j
  · exact checkedBlock12 j
  · exact checkedBlock13 j
  · exact checkedBlock14 j
  · exact checkedBlock15 j
  · exact checkedBlock16 j
  · exact checkedBlock17 j
  · exact checkedBlock18 j
  · exact checkedBlock19 j
  · exact checkedBlock20 j
  · exact checkedBlock21 j
  · exact checkedBlock22 j
  · exact checkedBlock23 j
  · exact checkedBlock24 j
  · exact checkedBlock25 j
  · exact checkedBlock26 j
  · exact checkedBlock27 j
  · exact checkedBlock28 j
  · exact checkedBlock29 j
  · exact checkedBlock30 j
  · exact checkedBlock31 j
  · exact checkedBlock32 j
  · exact checkedBlock33 j
  · exact checkedBlock34 j
  · exact checkedBlock35 j
  · exact checkedBlock36 j
  · exact checkedBlock37 j
  · exact checkedBlock38 j
  · exact checkedBlock39 j
  · exact checkedBlock40 j
  · exact checkedBlock41 j
  · exact checkedBlock42 j
  · exact checkedBlock43 j
  · exact checkedBlock44 j
  · exact checkedBlock45 j
  · exact checkedBlock46 j
  · exact checkedBlock47 j
  · exact checkedBlock48 j
  · exact checkedBlock49 j
  · exact checkedBlock50 j
  · exact checkedBlock51 j
  · exact checkedBlock52 j
  · exact checkedBlock53 j
  · exact checkedBlock54 j
  · exact checkedBlock55 j
  · exact checkedBlock56 j
  · exact checkedBlock57 j
  · exact checkedBlock58 j
  · exact checkedBlock59 j
  · exact checkedBlock60 j
  · exact checkedBlock61 j
  · exact checkedBlock62 j
  · exact checkedBlock63 j

theorem every_blockClaim (i : Fin 512) : blockClaim i := by
  let b : Fin 64 := ⟨i.1 / 8, by omega⟩
  let j : Fin 8 := ⟨i.1 % 8, by omega⟩
  have he : blockIndex b.1 j = i := by
    apply Fin.ext
    change (8 * (i.1 / 8) + i.1 % 8) % 512 = i.1
    omega
  exact he ▸ checkedBlock b j

end Grassmann.DegreeOne.Polar.RankThree
