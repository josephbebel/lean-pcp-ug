import Mathlib.Data.List.Basic

namespace PCP.HarshaSudan

/-- The `w`-bit block at `address` of `proof`, padded with `false` if the proof is too short. -/
def proofReadBlock (w address : ℕ) (proof : List Bool) : List Bool :=
  (proof.drop (address*w) ++ List.replicate w false).take w

theorem proofReadBlock_length (w address : ℕ) (proof : List Bool) :
    (proofReadBlock w address proof).length=w := by
  simp only [proofReadBlock,List.length_take,List.length_append,List.length_replicate]
  exact Nat.min_eq_left (by omega)

end PCP.HarshaSudan
