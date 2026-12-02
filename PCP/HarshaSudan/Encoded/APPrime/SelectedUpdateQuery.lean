import PCP.HarshaSudan.Encoded.APPrime.UpdatePoint
import PCP.HarshaSudan.Encoded.APPrimeGrid.Enum
import PCP.HarshaSudan.GapPCS.Circuit

/-!
# The coordinate-update query at a selected point

`selectedUpdateQueryPoint_reflect` shows that each row of `selectedUpdatePointProgram` decodes to
the `AP′` update query point `queryPoint … (Sum.inr (Sum.inr (Sum.inl (j, l))))` for coordinate
`j` and grid element `l`, with the grid listed by `canonicalPrimeGridEnum` in numeric order of the
coefficient words.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

set_option maxHeartbeats 200000

attribute [local irreducible] selectedPointEquiv boolFunIndex

/-- The `l`-th element of the grid `ι(H)` in the order `canonicalPrimeGridEnum` is `ι` applied to
the field element whose coefficient word is the binary expansion of `l`. -/
theorem canonicalBinaryGridEnum_val (inner : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fintype (AdjoinRoot (modulus inner))]
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (iota : AdjoinRoot (modulus inner) →+* F)
    (hcard : Fintype.card (AdjoinRoot (modulus inner)) = 2 ^ inner.length)
    (hdegree : (modulus inner).natDegree = inner.length)
    (l : Fin (gridOf iota).card) :
    ((canonicalPrimeGridEnum iota inner.length
      (quotientCoeffEquiv (modulus inner) inner.length (modulus_monic inner) hdegree)
      hcard l : gridOf iota) : F) =
      iota (AdjoinRoot.mk (modulus inner) (decode (List.ofFn
        ((boolFunIndex inner.length).symm
          (Fin.cast ((card_gridOf iota).trans hcard) l))))) := by
  rw [canonicalPrimeGridEnum_val]
  have he : (finCongr hcard) ((finCongr (card_gridOf iota)) l) =
      Fin.cast ((card_gridOf iota).trans hcard) l := Fin.ext rfl
  rw [he]
  rfl

/-- Row `row` of `selectedUpdatePointProgram` decodes to row `row` of the `AP′` update query point
for coordinate `j` and grid element `l` at the point of rank `c`.  The grid is ordered by
`canonicalPrimeGridEnum`, the numeric order of coefficient words. -/
theorem selectedUpdateQueryPoint_reflect (inner outer beta : List Bool)
    (m : ℕ) (q : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [Fintype (AdjoinRoot (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (hinnerCard : Fintype.card (AdjoinRoot (modulus inner)) = 2 ^ inner.length)
    (houterCard : Fintype.card (AdjoinRoot (modulus outer)) = 2 ^ outer.length)
    (hinnerDegree : (modulus inner).natDegree = inner.length)
    (houterDegree : (modulus outer).natDegree = outer.length)
    (houterPos : 0 < outer.length)
    (hq : q.length = 2 ^ outer.length)
    (hcap : 2 ^ inner.length ≤ 2 ^ outer.length)
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (rhoHat : Fin 6 → Matrix (Fin m) (Fin m) (AdjoinRoot (modulus outer)))
    (c : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ m))
    (j : Fin m)
    (l : Fin (gridOf
      (AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom).card)
    (row : Fin (m + 1)) :
    let iota := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let enum := canonicalPrimeGridEnum iota inner.length
      (quotientCoeffEquiv (modulus inner) inner.length
        (modulus_monic inner) hinnerDegree) hinnerCard
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (selectedUpdatePointProgram (wirePair inner (wirePair outer (wirePair beta
        (wirePair q
          (wirePair (List.replicate m false)
            (wirePair (List.replicate c.val true)
              (wirePair (List.replicate j.val false)
                (List.replicate l.val true))))))))) row.val)) =
      queryPoint m (gridOf iota).card
        (fun i => (AdjoinRoot.mk (modulus outer) (decode beta)) ^ (i.val + 1))
        (fun q => (enum q : AdjoinRoot (modulus outer)))
        rhoHat
        ((selectedPointEquiv
          (quotientCoeffEquiv (modulus outer) outer.length
            (modulus_monic outer) houterDegree) houterCard).symm c)
        (Sum.inr (Sum.inr (Sum.inl (j, l)))) row := by
  let iota := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  let enum := canonicalPrimeGridEnum iota inner.length
    (quotientCoeffEquiv (modulus inner) inner.length
      (modulus_monic inner) hinnerDegree) hinnerCard
  have hgridCard : (gridOf iota).card = 2 ^ inner.length := by
    rw [card_gridOf, hinnerCard]
  let lBits : Fin (2 ^ inner.length) := Fin.cast hgridCard l
  have hpoint := selectedUpdatePointProgram_reflect inner outer beta m q j lBits
    houterCard (modulus_monic outer) houterDegree houterPos hq c hcap hroot row
  simp only [lBits, Fin.val_cast] at hpoint
  simp only [queryPoint, Fin.val_succ, Fin.val_castSucc]
  rw [canonicalBinaryGridEnum_val inner iota hinnerCard hinnerDegree]
  exact hpoint

end BinaryPolynomial
end
end PCP.HarshaSudan
