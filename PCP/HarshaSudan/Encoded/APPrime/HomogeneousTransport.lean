import PCP.HarshaSudan.Encoded.APPrime.Projection
import PCP.HarshaSudan.Encoded.MIP.HomogeneousVector
import PCP.HarshaSudan.Encoded.MIP.FrontierTape

/-!
# Homogeneous matrix queries commute with the field embedding

The sparse homogeneous matrices of the `AP′` instance commute with the embedding of the inner
binary field into the outer one (`rhoHomogeneousStep_map`), so the encoded matrix query is
correct at arbitrary outer points for both successor matrices
(`homogeneousMatrixVectorProgram_lift_reflect`).
-/

namespace PCP.HarshaSudan
section
namespace BinaryPolynomial

open PCP.HarshaSudan UniqueGames.DKKMS

/-- The sparse homogeneous matrix `rhoHomogeneousStep α m b` commutes with any ring hom `ι`:
mapping its entries by `ι` gives the matrix built from `ι α`. -/
theorem rhoHomogeneousStep_map {H F : Type*} [Field H] [Field F]
    (iota : H →+* F) (alpha : H) (m : ℕ) (b : Bool) :
    (rhoHomogeneousStep alpha m b).map iota =
      rhoHomogeneousStep (iota alpha) m b := by
  funext r c
  simp only [rhoHomogeneousStep, scaledSelect, homogeneousStepCo, Matrix.map,
    Matrix.add_apply, Matrix.of_apply, map_add, apply_ite, map_zero, map_pow]
  split_ifs <;> simp_all

/-- Correctness of `homogeneousMatrixVectorProgram b` over the outer field: for an embedding `ι`
of the inner field sending its root to the decoded `beta`, block `i` of the program's output
decodes to coordinate `i` of the padded matrix `apPrimePaddedRhoHat ι … (if b then 2 else 1)`
applied to the decoded slots of `point`.  This holds for both successor matrices and at arbitrary
outer points. -/
theorem homogeneousMatrixVectorProgram_lift_reflect (b : Bool)
    (inner outer beta : List Bool)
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
    (point : RandTape (outer.length * (m + 2))) (i : Fin (m + 2)) :
    let iota := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    AdjoinRoot.mk (modulus outer) (decode (frontierFieldSlot outer.length
      (homogeneousMatrixVectorProgram b
        (wirePair outer (wirePair beta (wirePair (List.replicate m false) (List.ofFn point)))))
      i.val)) =
      (apPrimePaddedRhoHat iota
        (colorAPPrimeInstance TH tag CA (AdjoinRoot.root (modulus inner)) L)
        (if b then 2 else 1)).mulVec
          (fun j => AdjoinRoot.mk (modulus outer) (decode
            (List.ofFn (mipTapeSlots outer.length (m + 2) point j)))) i := by
  let iota := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  have ha : iota (AdjoinRoot.root (modulus inner)) =
      AdjoinRoot.mk (modulus outer) (decode beta) := by
    exact AdjoinRoot.liftAlgHom_root _ _ _ hroot
  have hm := rhoHomogeneousStep_map iota (AdjoinRoot.root (modulus inner)) m b
  rw [ha] at hm
  rw [homogeneousMatrixVectorProgram_reflect]
  have hx (j : Fin (m + 1)) := frontierFieldSlot_reflect point j.castSucc
  simp only [Fin.val_castSucc] at hx
  simp_rw [hx]
  rw [← rhoHomogeneousStep_mulVec
    (AdjoinRoot.mk (modulus outer) (decode beta)) b
    (fun j => AdjoinRoot.mk (modulus outer) (decode
      (List.ofFn (mipTapeSlots outer.length (m + 2) point j))))]
  induction i using Fin.lastCases with
  | last => simp [apPrimePaddedRhoHat, Matrix.mulVec, dotProduct]
  | cast i =>
      simp only [Fin.snoc_castSucc, apPrimePaddedRhoHat, Fin.lastCases_castSucc,
        Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro c hc
      have he := congrFun (congrFun hm i) c
      simp only [Matrix.map, Matrix.of_apply] at he
      cases b with
      | false =>
          change rhoHomogeneousStep _ m false i c * _ =
            iota (rhoHomogeneousStep _ m false i c) * _
          rw [he]
      | true =>
          change rhoHomogeneousStep _ m true i c * _ =
            iota (rhoHomogeneousStep _ m true i c) * _
          rw [he]

end BinaryPolynomial
end
end PCP.HarshaSudan
