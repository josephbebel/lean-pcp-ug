import PCP.HarshaSudan.Encoded.MIP.HomogeneousVector
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.BinaryField.QuotientCoeffEquiv
import PCP.HarshaSudan.AP.Hardness

/-!
# The homogeneous successor at a selected point

For the point `x ∈ 𝔽^(m+2)` with index `j` (`selectedPointEquiv`), whose coordinates are written by
`selectedPointVectorProgram`, the words computed by `homogeneousMatrixVectorProgram b` decode in
`GF(2)[X]/(lower)` to the entries of `rhoHomogeneousStep α m b` applied to `x`, followed by a zero
entry (`homogeneousMatrixVectorProgram_selectedPoint_reflect`). These are the coordinates of the
homogeneous successor query of the AP′ instance in Harsha–Sudan, *Small PCPs with low query
complexity*.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

/-- Block `i` of `homogeneousMatrixVectorProgram b`, applied to the coordinates of the point `x`
with index `j`, decodes to entry `i` of `(rhoHomogeneousStep α m b).mulVec x` followed by a zero
entry. -/
theorem homogeneousMatrixVectorProgram_selectedPoint_reflect
    (b : Bool) (lower alpha : List Bool) [Fact (Irreducible (modulus lower))]
    [Fintype (AdjoinRoot (modulus lower))]
    (hcard : Fintype.card (AdjoinRoot (modulus lower)) = 2 ^ lower.length)
    (m : ℕ) [NeZero m]
    (j : Fin (Fintype.card (AdjoinRoot (modulus lower)) ^ (m + 2)))
    (i : Fin (m + 2)) :
    let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
      (modulus_monic lower)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
    let x := (selectedPointEquiv fieldBits hcard).symm j
    let flat := selectedPointVectorProgram
      (wirePair (wirePair lower (wirePair (List.replicate (2 ^ lower.length) true)
        (List.replicate j.val true))) (List.replicate (m + 2) false))
    AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
      (homogeneousMatrixVectorProgram b
        (wirePair lower (wirePair alpha (wirePair (List.replicate m false) flat)))) i.val)) =
      Fin.snoc (n := m + 1) (α := fun _ => AdjoinRoot (modulus lower))
        ((rhoHomogeneousStep (AdjoinRoot.mk (modulus lower) (decode alpha)) m b).mulVec x)
        0 i := by
  let fieldBits := quotientCoeffEquiv (modulus lower) lower.length
    (modulus_monic lower)
    (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree lower))
  let x := (selectedPointEquiv fieldBits hcard).symm j
  let flat := selectedPointVectorProgram
    (wirePair (wirePair lower (wirePair (List.replicate (2 ^ lower.length) true)
      (List.replicate j.val true))) (List.replicate (m + 2) false))
  change AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length
    (homogeneousMatrixVectorProgram b
      (wirePair lower (wirePair alpha (wirePair (List.replicate m false) flat)))) i.val)) = _
  rw [homogeneousMatrixVectorProgram_reflect]
  have hx (k : Fin (m + 1)) :
      AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length flat k.val)) =
        x k.castSucc := by
    have hword := selectedPointVectorProgram_reflect_wire fieldBits hcard lower
      (List.replicate (2 ^ lower.length) true) rfl (by simp) j k.castSucc
    change frontierFieldSlot lower.length flat k.val =
      List.ofFn (fieldBits.symm (x k.castSucc)) at hword
    rw [hword]
    change fieldBits (fieldBits.symm (x k.castSucc)) = x k.castSucc
    exact fieldBits.apply_symm_apply _
  have hfun : (fun k : Fin (m + 1) =>
      AdjoinRoot.mk (modulus lower) (decode (frontierFieldSlot lower.length flat k.val))) =
      (fun k => x k.castSucc) := by
    funext k
    exact hx k
  rw [hfun, ← rhoHomogeneousStep_mulVec]

end BinaryPolynomial
end
end PCP.HarshaSudan
