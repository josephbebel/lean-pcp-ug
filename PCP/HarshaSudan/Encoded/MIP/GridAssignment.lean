import PCP.HarshaSudan.Encoded.MIP.GridDigit
import PCP.HarshaSudan.Encoded.MIP.PointIndex

/-!
# The assignment table on the canonical grid

The low-degree extension `lowDegreeExtensionOfAssignment` interpolates an assignment
`a : Fin k → 𝔽` placed on the grid points `canonicalGridTupleEmbedding j` and extended by zero.
This file shows that this table is a lookup by rank: a grid tuple `y` carries `a (rank y)` when its
base-`N` rank `canonicalGridTupleRank y` is below `k`, and `0` otherwise
(`canonicalGrid_extend_eq`).
-/

namespace PCP.HarshaSudan
section

open UniqueGames.DKKMS

/-- The rank of a tuple of canonical grid points: the number in `Fin (N^r)` whose base-`N` digits
are the coefficient ranks of its coordinates. It inverts `canonicalGridTupleEmbedding`
(`canonicalGridTupleRank_embed`). -/
def canonicalGridTupleRank {F : Type*} [DecidableEq F] {E N r : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F) (hcap : N ≤ 2 ^ E)
    (y : Fin r → canonicalGrid fieldBits hcap) : Fin (N ^ r) :=
  finFunctionFinEquiv (fun i =>
    ⟨((boolFunIndex E) (fieldBits.symm (y i).val)).val,
      (mem_canonicalGrid_iff fieldBits hcap (y i).val).mp (y i).property⟩)

theorem canonicalGridTupleRank_embed {F : Type*} [DecidableEq F]
    {E N k r : ℕ} (fieldBits : (Fin E → Bool) ≃ F)
    (hcap : N ≤ 2 ^ E) (hk : k ≤ N ^ r) (j : Fin k) :
    canonicalGridTupleRank fieldBits hcap
      (canonicalGridTupleEmbedding fieldBits hcap hk j) =
      Fin.castLE hk j := by
  unfold canonicalGridTupleRank
  have hdigits :
      (fun i : Fin r =>
        ⟨((boolFunIndex E) (fieldBits.symm
          ((canonicalGridTupleEmbedding fieldBits hcap hk j) i).val)).val,
          (mem_canonicalGrid_iff fieldBits hcap
            ((canonicalGridTupleEmbedding fieldBits hcap hk j) i).val).mp
              ((canonicalGridTupleEmbedding fieldBits hcap hk j) i).property⟩ : Fin r → Fin N) =
      finFunctionFinEquiv.symm (Fin.castLE hk j) := by
    funext i
    apply Fin.ext
    change ((boolFunIndex E) (fieldBits.symm
      (fieldBits ((boolFunIndex E).symm
        (Fin.castLE hcap ((finFunctionFinEquiv.symm (Fin.castLE hk j)) i)))))).val =
      ((finFunctionFinEquiv.symm (Fin.castLE hk j)) i).val
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    rfl
  rw [hdigits, Equiv.apply_symm_apply]

theorem canonicalGridTupleEmbedding_rank {F : Type*} [DecidableEq F]
    {E N k r : ℕ} (fieldBits : (Fin E → Bool) ≃ F)
    (hcap : N ≤ 2 ^ E) (hk : k ≤ N ^ r)
    (y : Fin r → canonicalGrid fieldBits hcap)
    (hy : (canonicalGridTupleRank fieldBits hcap y).val < k) :
    canonicalGridTupleEmbedding fieldBits hcap hk
      ⟨(canonicalGridTupleRank fieldBits hcap y).val, hy⟩ = y := by
  funext i
  apply Subtype.ext
  change fieldBits ((boolFunIndex E).symm
    (Fin.castLE hcap
      ((finFunctionFinEquiv.symm (Fin.castLE hk
        ⟨(canonicalGridTupleRank fieldBits hcap y).val, hy⟩)) i))) = (y i).val
  have hcast : Fin.castLE hk
      ⟨(canonicalGridTupleRank fieldBits hcap y).val, hy⟩ =
      canonicalGridTupleRank fieldBits hcap y := Fin.ext rfl
  rw [hcast]
  have hread : (finFunctionFinEquiv.symm
      (canonicalGridTupleRank fieldBits hcap y)) i =
      ⟨((boolFunIndex E) (fieldBits.symm (y i).val)).val,
        (mem_canonicalGrid_iff fieldBits hcap (y i).val).mp (y i).property⟩ := by
    exact congrFun (Equiv.symm_apply_apply finFunctionFinEquiv _) i
  rw [hread]
  have hidx : Fin.castLE hcap
      ⟨((boolFunIndex E) (fieldBits.symm (y i).val)).val,
        (mem_canonicalGrid_iff fieldBits hcap (y i).val).mp (y i).property⟩ =
      boolFunIndex E (fieldBits.symm (y i).val) := Fin.ext rfl
  rw [hidx, Equiv.symm_apply_apply, Equiv.apply_symm_apply]

/-- The extension by zero of an assignment `a : Fin k → 𝔽` along `canonicalGridTupleEmbedding`,
the table interpolated by `lowDegreeExtensionOfAssignment`, is `a (rank y)` at a grid tuple `y` of
rank below `k` and `0` at every other grid tuple. -/
theorem canonicalGrid_extend_eq {F : Type*} [Zero F] [DecidableEq F]
    {E N k r : ℕ} (fieldBits : (Fin E → Bool) ≃ F)
    (hcap : N ≤ 2 ^ E) (hk : k ≤ N ^ r)
    (a : Fin k → F) (y : Fin r → canonicalGrid fieldBits hcap) :
    Function.extend (canonicalGridTupleEmbedding fieldBits hcap hk) a
      (fun _ => 0) y =
      if h : (canonicalGridTupleRank fieldBits hcap y).val < k then
        a ⟨(canonicalGridTupleRank fieldBits hcap y).val, h⟩ else 0 := by
  by_cases h : (canonicalGridTupleRank fieldBits hcap y).val < k
  · rw [dite_eq_left h]
    have hy := canonicalGridTupleEmbedding_rank fieldBits hcap hk y h
    calc
      Function.extend (canonicalGridTupleEmbedding fieldBits hcap hk) a
          (fun _ => 0) y =
          Function.extend (canonicalGridTupleEmbedding fieldBits hcap hk) a
            (fun _ => 0)
              (canonicalGridTupleEmbedding fieldBits hcap hk
                ⟨(canonicalGridTupleRank fieldBits hcap y).val, h⟩) := by
            rw [hy]
      _ = a ⟨(canonicalGridTupleRank fieldBits hcap y).val, h⟩ :=
        (canonicalGridTupleEmbedding fieldBits hcap hk).injective.extend_apply
          a (fun _ => 0) ⟨(canonicalGridTupleRank fieldBits hcap y).val, h⟩
  · rw [dite_eq_right h]
    apply Function.extend_apply'
    intro ⟨j, hj⟩
    have hrank := canonicalGridTupleRank_embed fieldBits hcap hk j
    rw [hj] at hrank
    exact h (by rw [hrank]; exact j.isLt)

/-- With `N = 2^E`, `gridDigitProgram i` on `j` in unary outputs the coefficient word of coordinate
`i` of the point `(selectedPointEquiv fieldBits hcard).symm j`. These coordinates are the inputs of
the query points `constraintQueryPoints`. -/
theorem gridDigitProgram_selectedPoint_coordinate {F : Type*} [Fintype F] {E m : ℕ}
    (fieldBits : (Fin E → Bool) ≃ F)
    (hcard : Fintype.card F = 2 ^ E)
    (lower : List Bool) (hlower : lower.length = E)
    (j : Fin (Fintype.card F ^ m)) (i : Fin m) :
    gridDigitProgram i.val
      (wirePair lower (wirePair (List.replicate (2 ^ E) true)
        (List.replicate j.val true))) =
      List.ofFn (fieldBits.symm
        ((selectedPointEquiv fieldBits hcard).symm j i)) := by
  cases hlower
  have heq : ((boolFunIndex lower.length).symm
      ⟨j.val / (2 ^ lower.length) ^ i.val % (2 ^ lower.length),
        Nat.mod_lt _ (pow_pos (by omega) _)⟩) =
        fieldBits.symm ((selectedPointEquiv fieldBits hcard).symm j i) := by
    apply (boolFunIndex lower.length).injective
    apply Fin.ext
    simp only [Equiv.apply_symm_apply]
    exact (selectedPointEquiv_digit fieldBits hcard j i).symm
  erw [gridDigitProgram_reflect lower (List.replicate (2 ^ lower.length) true)
    (List.replicate j.val true) i.val (by simp) (by simp)]
  simpa using heq

end
end PCP.HarshaSudan
