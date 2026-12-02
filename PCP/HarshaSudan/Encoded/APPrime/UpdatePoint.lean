import PCP.HarshaSudan.Encoded.APPrimeGrid.Value
import PCP.HarshaSudan.Encoded.MIP.PointVector
import PCP.HarshaSudan.Encoded.BinaryField.FrontierArithmetic
import UniqueGames.DKKMS.WirePair

/-!
# The coordinate-update query of `AP'` at an indexed field point

Polynomial-time word programs for the coordinate-update question of the problem `AP'`
(Definition 22 of Harsha–Sudan, *Small PCPs with low query complexity*): from the index of a point
of `F^m` (`F` the outer binary field) they produce that point with its `j`-th coordinate replaced
by an element of the embedded inner field, preceded by the selector word `beta^(j+2)`.
`selectedUpdatePointProgram_reflect` gives the field value of every row of the output.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan Polynomial UniqueGames.DKKMS

/-- The first `n` rows produced by `updatePointTailProgram`: row `i < n` is `grid` if `i = j` and
row `i` of `point` otherwise. -/
def updatePointRows (control : List Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => updatePointRows control n ++
      (if List.replicate n false = wirePairSuffix (wirePairSuffix (wirePairSuffix control)) then
        wirePairPrefix (wirePairSuffix (wirePairSuffix control))
      else frontierFieldSlot (wirePairPrefix control).length
        (wirePairPrefix (wirePairSuffix control)) n)

/-- Enumerate the requested rows and replace the selected coordinate. -/
def updatePointTailProgram (z : List Bool) : List Bool :=
  updatePointRows (wirePairPrefix z) (wirePairSuffix z).length


theorem updatePointRows_length (outer point grid j : List Bool) (m n : ℕ)
    (hpoint : point.length = m * outer.length)
    (hgrid : grid.length = outer.length) (hn : n ≤ m) :
    (updatePointRows (wirePair outer (wirePair point (wirePair grid j))) n).length =
      n * outer.length := by
  induction n with
  | zero => simp [updatePointRows]
  | succ n ih =>
      have hn' : n ≤ m := by omega
      have hnm : n < m := by omega
      simp only [updatePointRows, List.length_append, ih hn', wirePairPrefix_wirePair, wirePairSuffix_wirePair]
      by_cases h : List.replicate n false = j
      · simp [h, hgrid, Nat.succ_mul]
      · simp [h, frontierFieldSlot_length_of_flat outer point m n hpoint hnm, Nat.succ_mul]

theorem updatePointTailProgram_eq (outer point grid j : List Bool) (m : ℕ) :
    updatePointTailProgram (wirePair (wirePair outer (wirePair point (wirePair grid j)))
      (List.replicate m false)) =
      updatePointRows (wirePair outer (wirePair point (wirePair grid j))) m := by
  simp only [updatePointTailProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]

theorem updatePointRows_eq_flatten (outer point grid j : List Bool) (m : ℕ) :
    updatePointRows (wirePair outer (wirePair point (wirePair grid j))) m =
      ((List.range m).map (fun i => if List.replicate i false = j then grid
        else frontierFieldSlot outer.length point i)).flatten := by
  induction m with
  | zero => simp [updatePointRows]
  | succ m ih =>
      simp only [updatePointRows, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
        List.range_succ, List.map_append, List.map_singleton,
        List.flatten_append, List.flatten_singleton]
      rw [ih]

/-- The row fold changes exactly the chosen coordinate: row `i` of the output is `grid` if `i = j`
and row `i` of `point` otherwise. -/
theorem updatePointTailProgram_block (outer point grid : List Bool) (m : ℕ)
    (j i : Fin m) (hpoint : point.length = m * outer.length)
    (hgrid : grid.length = outer.length) :
    frontierFieldSlot outer.length (updatePointTailProgram
      (wirePair (wirePair outer (wirePair point (wirePair grid (List.replicate j.val false))))
        (List.replicate m false))) i.val =
      if i = j then grid else frontierFieldSlot outer.length point i.val := by
  rw [updatePointTailProgram_eq outer point grid _ m,
    updatePointRows_eq_flatten]
  let bs := (List.range m).map (fun n => if List.replicate n false = List.replicate j.val false then
    grid else frontierFieldSlot outer.length point n)
  have hwidth : ∀ w ∈ bs, w.length = outer.length := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨n, hn, rfl⟩
    have hnm : n < m := List.mem_range.mp hn
    by_cases h : List.replicate n false = List.replicate j.val false
    · simp [h, hgrid]
    · simp [h, frontierFieldSlot_length_of_flat outer point m n hpoint hnm]
  have hi : i.val < bs.length := by
    simp [bs]
  have hblock : frontierFieldSlot outer.length bs.flatten i.val = bs[i.val] := by
    simpa only [frontierFieldSlot, Nat.mul_comm outer.length] using
      take_drop_flatten_of_length outer.length bs hwidth i.val hi
  simp only [bs, List.getElem_map, List.getElem_range] at hblock
  rw [hblock]
  by_cases hij : i = j
  · simp [hij]
  · have hv : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hv]

/-- Input is `wirePair inner (wirePair outer (wirePair beta (wirePair cap (wirePair m
(wirePair pointIndex (wirePair j l))))))`. The output is the outer-field point of
index `pointIndex` with its `j`th coefficient word replaced by the embedded grid value
at numeric rank `l`. -/
def selectedUpdateTailProgram (z : List Bool) : List Bool :=
  let inner := wirePairPrefix z
  let outerFrame := wirePairSuffix z
  let outer := wirePairPrefix outerFrame
  let betaFrame := wirePairSuffix outerFrame
  let beta := wirePairPrefix betaFrame
  let capFrame := wirePairSuffix betaFrame
  let cap := wirePairPrefix capFrame
  let dimensionFrame := wirePairSuffix capFrame
  let m := wirePairPrefix dimensionFrame
  let indexFrame := wirePairSuffix dimensionFrame
  let index := wirePairPrefix indexFrame
  let slots := wirePairSuffix indexFrame
  let j := wirePairPrefix slots
  let l := wirePairSuffix slots
  let point := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair (List.replicate cap.length true) index)) m)
  let grid := embeddedGridWordProgram
    (wirePair inner (wirePair outer (wirePair beta (wirePair cap l))))
  updatePointTailProgram (wirePair (wirePair outer (wirePair point (wirePair grid j))) m)

theorem selectedUpdateTailProgram_length (inner outer beta : List Bool)
    (m : ℕ) (cap : List Bool) (index j l : List Bool) :
    (selectedUpdateTailProgram (wirePair inner (wirePair outer (wirePair beta
      (wirePair cap (wirePair (List.replicate m false)
        (wirePair index (wirePair j l)))))))).length = m * outer.length := by
  have hpoint := selectedPointVectorProgram_length_wire outer
    (List.replicate cap.length true) index m
  have hgrid := embeddedGridWordProgram_length inner outer beta cap l
  simp only [selectedUpdateTailProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [updatePointTailProgram_eq outer _ _ j m]
  exact updatePointRows_length outer _ _ j m m hpoint hgrid le_rfl

/-- In the outer field, coordinate `i` of the output of `selectedUpdateTailProgram` is the
embedded inner-field element of rank `l` if `i = j`, and coordinate `i` of the point with index
`pointIndex` otherwise. -/
theorem selectedUpdateTailProgram_reflect (inner outer beta : List Bool)
    (m : ℕ) (q : List Bool) (j i : Fin m) (l : Fin (2 ^ inner.length))
    [Fintype (AdjoinRoot (modulus outer))]
    (houter : Fintype.card (AdjoinRoot (modulus outer)) = 2 ^ outer.length)
    (hmonic : (modulus outer).Monic)
    (hdegree : (modulus outer).natDegree = outer.length)
    (hq : q.length = 2 ^ outer.length)
    (pointIndex : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ m))
    (hinnerCap : 2 ^ inner.length ≤ 2 ^ outer.length)
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0) :
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (selectedUpdateTailProgram (wirePair inner (wirePair outer (wirePair beta
        (wirePair q
          (wirePair (List.replicate m false)
            (wirePair (List.replicate pointIndex.val true)
              (wirePair (List.replicate j.val false)
                (List.replicate l.val true))))))))) i.val)) =
      if i = j then
        (AdjoinRoot.liftAlgHom (modulus inner)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
          (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
          (AdjoinRoot.mk (modulus inner)
            (decode (List.ofFn ((boolFunIndex inner.length).symm l))))
      else
        (selectedPointEquiv
          (quotientCoeffEquiv (modulus outer) outer.length hmonic hdegree)
          houter).symm pointIndex i := by
  let cap := q
  let index := List.replicate pointIndex.val true
  let grid := embeddedGridWordProgram
    (wirePair inner (wirePair outer (wirePair beta (wirePair cap (List.replicate l.val true)))))
  let point := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair (List.replicate cap.length true) index))
      (List.replicate m false))
  have hpoint : point.length = m * outer.length :=
    selectedPointVectorProgram_length_wire outer _ index m
  have hgrid : grid.length = outer.length :=
    embeddedGridWordProgram_length inner outer beta cap _
  simp only [selectedUpdateTailProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  change AdjoinRoot.mk (modulus outer)
      (decode (frontierFieldSlot outer.length (updatePointTailProgram
        (wirePair (wirePair outer (wirePair point (wirePair grid (List.replicate j.val false))))
          (List.replicate m false))) i.val)) = _
  rw [updatePointTailProgram_block outer point grid m j i hpoint hgrid]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    exact embeddedGridWordProgram_reflect inner outer beta cap l
      (by simpa [cap, hq] using hinnerCap) hroot
  · simp only [hij, ite_false]
    have hword := selectedPointVectorProgram_reflect_wire
      (quotientCoeffEquiv (modulus outer) outer.length hmonic hdegree)
      houter outer (List.replicate cap.length true) rfl (by simp [cap, hq])
      pointIndex i
    simp only [point, cap] at hword ⊢
    erw [hword]
    change (quotientCoeffEquiv (modulus outer) outer.length hmonic hdegree)
      ((quotientCoeffEquiv (modulus outer) outer.length hmonic hdegree).symm
        ((selectedPointEquiv
          (quotientCoeffEquiv (modulus outer) outer.length hmonic hdegree)
          houter).symm pointIndex i)) = _
    exact Equiv.apply_symm_apply _ _

/-- The full coordinate-update question of `AP'`: the selector word `beta^(j+2)` (the node
`fs j.castSucc.succ`), padded to the field width, followed by the updated field point computed by
`selectedUpdateTailProgram`. -/
def selectedUpdatePointProgram (z : List Bool) : List Bool :=
  let outerFrame := wirePairSuffix z
  let betaFrame := wirePairSuffix outerFrame
  let outer := wirePairPrefix outerFrame
  let beta := wirePairPrefix betaFrame
  let capFrame := wirePairSuffix betaFrame
  let dimensionFrame := wirePairSuffix capFrame
  let indexFrame := wirePairSuffix dimensionFrame
  let j := wirePairPrefix (wirePairSuffix indexFrame)
  let headWord := padCoefficientWord outer.length ((frontierGraphModularMul outer beta)^[j.length + 2] [true])
  headWord ++ selectedUpdateTailProgram z

theorem selectedUpdatePointProgram_length (inner outer beta : List Bool)
    (m : ℕ) (cap : List Bool) (index j l : List Bool) :
    (selectedUpdatePointProgram (wirePair inner (wirePair outer (wirePair beta
      (wirePair cap (wirePair (List.replicate m false)
        (wirePair index (wirePair j l)))))))).length = (m + 1) * outer.length := by
  simp only [selectedUpdatePointProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair,
    List.length_append, padCoefficientWord_length]
  rw [selectedUpdateTailProgram_length inner outer beta m cap index j l]
  ring

theorem frontierFieldSlot_zero_append (width : ℕ) (head tail : List Bool)
    (h : head.length = width) :
    frontierFieldSlot width (head ++ tail) 0 = head := by
  rw [frontierFieldSlot, Nat.mul_zero, List.drop_zero,
    List.take_append_of_le_length h.ge, List.take_of_length_le h.le]

theorem frontierFieldSlot_succ_append (width : ℕ) (head tail : List Bool)
    (h : head.length = width) (i : ℕ) :
    frontierFieldSlot width (head ++ tail) (i + 1) = frontierFieldSlot width tail i := by
  simp only [frontierFieldSlot, Nat.mul_succ]
  rw [Nat.add_comm, ← List.drop_drop,
    (congrArg (fun n => (head ++ tail).drop n) h.symm).trans List.drop_left]

theorem selectedUpdatePointProgram_head (inner outer beta : List Bool)
    (m : ℕ) (cap : List Bool) (index j l : List Bool)
    (houter : 0 < outer.length) :
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (selectedUpdatePointProgram (wirePair inner (wirePair outer (wirePair beta
        (wirePair cap (wirePair (List.replicate m false)
          (wirePair index (wirePair j l)))))))) 0)) =
      (AdjoinRoot.mk (modulus outer) (decode beta)) ^ (j.length + 2) := by
  simp only [selectedUpdatePointProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  rw [frontierFieldSlot_zero_append _ _ _ (padCoefficientWord_length outer.length _)]
  have hp : (((frontierGraphModularMul outer beta)^[j.length + 2]) [true]).length ≤
      outer.length := by
    rw [Function.iterate_succ_apply']
    exact frontierGraphModularMul_length_le _ _ _
  rw [decode_padCoefficientWord outer.length _ hp, frontierLagrangePower_reflect]

theorem selectedUpdatePointProgram_tail (inner outer beta : List Bool)
    (m : ℕ) (cap : List Bool) (index j l : List Bool) (i : ℕ) :
    frontierFieldSlot outer.length
      (selectedUpdatePointProgram (wirePair inner (wirePair outer (wirePair beta
        (wirePair cap (wirePair (List.replicate m false)
          (wirePair index (wirePair j l)))))))) (i + 1) =
      frontierFieldSlot outer.length (selectedUpdateTailProgram
        (wirePair inner (wirePair outer (wirePair beta
          (wirePair cap (wirePair (List.replicate m false)
            (wirePair index (wirePair j l)))))))) i := by
  simp only [selectedUpdatePointProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  exact frontierFieldSlot_succ_append _ _ _ (padCoefficientWord_length outer.length _) i

/-- The field value of every row of `selectedUpdatePointProgram`: row `0` is `beta^(j+2)`, and the
remaining rows are the point with index `pointIndex` with coordinate `j` replaced by the embedded
inner-field element of rank `l` (the same `l` that indexes the amplification power). -/
theorem selectedUpdatePointProgram_reflect (inner outer beta : List Bool)
    (m : ℕ) (q : List Bool) (j : Fin m) (l : Fin (2 ^ inner.length))
    [Fintype (AdjoinRoot (modulus outer))]
    (houter : Fintype.card (AdjoinRoot (modulus outer)) = 2 ^ outer.length)
    (hmonic : (modulus outer).Monic)
    (hdegree : (modulus outer).natDegree = outer.length)
    (houterPos : 0 < outer.length)
    (hq : q.length = 2 ^ outer.length)
    (pointIndex : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ m))
    (hinnerCap : 2 ^ inner.length ≤ 2 ^ outer.length)
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (row : Fin (m + 1)) :
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (selectedUpdatePointProgram (wirePair inner (wirePair outer (wirePair beta
        (wirePair q
          (wirePair (List.replicate m false)
            (wirePair (List.replicate pointIndex.val true)
              (wirePair (List.replicate j.val false)
                (List.replicate l.val true))))))))) row.val)) =
      (Fin.cons
        ((AdjoinRoot.mk (modulus outer) (decode beta)) ^ (j.val + 2))
        (Function.update
          ((selectedPointEquiv
            (quotientCoeffEquiv (modulus outer) outer.length hmonic hdegree)
            houter).symm pointIndex) j
          ((AdjoinRoot.liftAlgHom (modulus inner)
            (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
            (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
            (AdjoinRoot.mk (modulus inner)
              (decode (List.ofFn ((boolFunIndex inner.length).symm l)))))) :
        Fin (m + 1) → AdjoinRoot (modulus outer)) row := by
  induction row using Fin.cases with
  | zero =>
      simp only [Fin.cons_zero]
      have h := selectedUpdatePointProgram_head inner outer beta m
        q
        (List.replicate pointIndex.val true)
        (List.replicate j.val false) (List.replicate l.val true) houterPos
      simp only [List.length_replicate] at h
      exact h
  | succ i =>
      simp only [Fin.cons_succ]
      simp only [Fin.val_succ]
      erw [selectedUpdatePointProgram_tail inner outer beta m
        q
        (List.replicate pointIndex.val true)
        (List.replicate j.val false) (List.replicate l.val true) i.val]
      erw [selectedUpdateTailProgram_reflect inner outer beta m q j i l
        houter hmonic hdegree hq pointIndex hinnerCap hroot]
      simp [Function.update_apply]

/-- Equal degree witnesses give the same canonical point numbering, even
when the two widths appear under different dependent quotient encodings. -/
theorem selectedPointEquiv_quotient_width (p : Polynomial (ZMod 2))
    (m a b : ℕ) (hp : p.Monic)
    (ha : p.natDegree = a) (hb : p.natDegree = b) (hab : a = b)
    [Fintype (AdjoinRoot p)]
    (hca : Fintype.card (AdjoinRoot p) = 2 ^ a)
    (hcb : Fintype.card (AdjoinRoot p) = 2 ^ b) :
    selectedPointEquiv (quotientCoeffEquiv p a hp ha) hca =
      (selectedPointEquiv (quotientCoeffEquiv p b hp hb) hcb :
        (Fin m → AdjoinRoot p) ≃
          Fin (Fintype.card (AdjoinRoot p) ^ m)) := by
  cases hab
  rfl

end BinaryPolynomial
end
end PCP.HarshaSudan
