import PCP.HarshaSudan.Encoded.APPrime.MatrixQuery
import PCP.HarshaSudan.Encoded.MIP.FrontierTape
import PCP.HarshaSudan.Encoded.MIP.PointVector

/-!
# The six-way matrix question dispatcher

`matrixQueryByIndexProgram` selects one of the six `AP′` matrix queries by a unary slot, and
`selectedMatrixQueryProgram` evaluates it at the point selected by its numeric rank.
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- The `k`-th matrix query `matrixQueryProgram k` at the point of `𝔽^(m+2)` with numeric rank
`pointRank` (in unary).  The input is `wirePair outer (wirePair beta (wirePair unaryQ (wirePair unaryM
pointRank)))`. -/
def selectedMatrixQueryProgram (k : Fin 6) (z : List Bool) : List Bool :=
  let outer := wirePairPrefix z
  let beta := wirePairPrefix (wirePairSuffix z)
  let rest := wirePairSuffix (wirePairSuffix z)
  let q := wirePairPrefix rest
  let m := wirePairPrefix (wirePairSuffix rest)
  let rank := wirePairSuffix (wirePairSuffix rest)
  let flat := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair q rank)) (m ++ [false, false]))
  matrixQueryProgram k (wirePair outer (wirePair beta (wirePair m flat)))

attribute [local irreducible] matrixQueryProgram selectedPointVectorProgram
  selectedPointEquiv

/-- Selects `selectedMatrixQueryProgram k`, where `k < 6` is the length of the unary slot.  The
input is `wirePair unarySlot queryInput`. -/
def matrixQueryByIndexProgram (z : List Bool) : List Bool :=
  let slot := (wirePairPrefix z).length
  selectedMatrixQueryProgram ⟨min slot 5, Nat.lt_of_le_of_lt (min_le_right _ _) (by decide)⟩
    (wirePairSuffix z)

theorem matrixQueryByIndexProgram_slot (k : Fin 6) (input : List Bool) :
    matrixQueryByIndexProgram (wirePair (List.replicate k.val false) input) =
      selectedMatrixQueryProgram k input := by
  simp only [matrixQueryByIndexProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair, List.length_replicate]
  congr 1
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ k.isLt))

theorem selectedMatrixQueryProgram_length (k : Fin 6)
    (outer beta q rank : List Bool) (m : ℕ) :
    (selectedMatrixQueryProgram k (wirePair outer (wirePair beta
      (wirePair q (wirePair (List.replicate m false) rank))))).length =
        (m + 3) * outer.length := by
  simp only [selectedMatrixQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hdim : List.replicate m false ++ [false, false] =
      List.replicate (m + 2) false := by
    rw [List.replicate_add]
    rfl
  rw [hdim]
  apply matrixQueryProgram_length
  exact selectedPointVectorProgram_length_wire outer q rank (m + 2)

/-- Row `row` of `selectedMatrixQueryProgram k` decodes to row `row` of the `AP′` matrix query
`queryPoint … (Sum.inr (Sum.inl k))` at the point of rank `c`. -/
theorem selectedMatrixQueryProgram_reflect (k : Fin 6) (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus inner))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (m : ℕ) [NeZero m]
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    {P : DeBruijnColorProblem}
    (TH : (Fin (m + 1) → AdjoinRoot (modulus inner)) → AdjoinRoot (modulus inner))
    (tag : Fin 4 → AdjoinRoot (modulus inner))
    (CA : ColorArithmetization P (AdjoinRoot (modulus inner))) (L : ℕ)
    [Fintype (AdjoinRoot (modulus outer))]
    (hcard : Fintype.card (AdjoinRoot (modulus outer)) = 2 ^ outer.length)
    (q : List Bool) (hq : q.length = 2 ^ outer.length)
    (c : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 2)))
    (h : ℕ) (hs : Fin h → AdjoinRoot (modulus outer)) (row : Fin (m + 3)) :
    let iota := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (selectedMatrixQueryProgram k (wirePair outer (wirePair beta
        (wirePair q
          (wirePair (List.replicate m false) (List.replicate c.val true)))))) row.val)) =
      queryPoint (m + 2) h
        (fun j => (AdjoinRoot.mk (modulus outer) (decode beta)) ^ (j.val + 1)) hs
        (apPrimeQueryRhoHat iota
          (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus inner)) L))
        ((selectedPointEquiv
          (quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
            (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)))
          hcard).symm c) (Sum.inr (Sum.inl k)) row := by
  let flat := selectedPointVectorProgram
    (wirePair (wirePair outer (wirePair q
      (List.replicate c.val true))) (List.replicate (m + 2) false))
  have hlen : flat.length = outer.length * (m + 2) := by
    erw [selectedPointVectorProgram_length_wire]
    exact Nat.mul_comm _ _
  let tape : RandTape (outer.length * (m + 2)) := fun i => flat.getD i.val false
  have htape : List.ofFn tape = flat := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j hj hj'
      simp [tape, List.getD, hj']
  have hx (j : Fin (m + 2)) :
      AdjoinRoot.mk (modulus outer) (decode
        (List.ofFn (mipTapeSlots outer.length (m + 2) tape j))) =
      ((selectedPointEquiv
        (quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
          (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)))
        hcard).symm c) j := by
    have hb := frontierFieldSlot_reflect tape j
    rw [htape] at hb
    rw [← hb, selectedPointVectorProgram_reflect_wire
      (quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)))
      hcard outer q rfl hq c j]
    change (quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
      (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer)))
      ((quotientCoeffEquiv (modulus outer) outer.length (modulus_monic outer)
        (Polynomial.natDegree_eq_of_degree_eq_some (modulus_degree outer))).symm _) = _
    exact Equiv.apply_symm_apply _ _
  have hquery := matrixQueryProgram_reflect k inner outer beta m hroot
    TH tag CA L tape h hs row
  simp_rw [hx] at hquery
  rw [htape] at hquery
  simp only [selectedMatrixQueryProgram, wirePairPrefix_wirePair, wirePairSuffix_wirePair]
  have hdim : List.replicate m false ++ [false, false] =
      List.replicate (m + 2) false := by
    rw [List.replicate_add]
    rfl
  rw [hdim]
  exact hquery

end BinaryPolynomial
end
end PCP.HarshaSudan
