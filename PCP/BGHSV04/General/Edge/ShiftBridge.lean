import PCP.BGHSV04.General.Edge.Branch
import PCP.BGHSV04.General.LowDegree.BundlingShift

/-!
# Reconciling the two Edge conventions over a general ambient space

Part of the general-`m` proof of Lemma 8.8 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan,
*Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*. The general-`m` case split of
Lemma 8.8 (`PCP.BGHSV04.General.CaseSplit`) states its Edge alternative with Equation (3) at the
unshifted ambient point, the form `correctedAlternatives_imply_structuredCktSatLegal_with_eval`
takes. The Claim 8.3 bound for the Edge test of the verifier
(`bundledPhysicalGeneralEdgeBranch_avg_distance_ge_claim83`) states its identity hypothesis with
`shiftedEdgeRule`, that is, Equation (3) at the shifted point `S^{⌊i/h⌋+1}(x)` of the paper, where
the bundled oracle stores the five values the Edge test reads.

This file proves the two facts that connect them.

* Polynomials: by `shiftedEdge_defect_rename`, if the five Edge values are the shifted readouts
  `shiftedEdgeValue` of the paper's values, the Equation (3) defect polynomial for the shifted rule
  is the renaming of the unshifted one along the shift permutation `cyclicShiftPerm`. With
  `rename_cyclicShiftPerm_ne_zero` and `totalDegree_rename_cyclicShiftPerm_le`, a nonzero
  unshifted defect polynomial of degree at most `D` (what the Edge alternative of the case split
  gives) yields the `hnonzero` and `hdeg` hypotheses of
  `edgeConsistency_eventProb_le_of_mvIdentity_at`.
* Probabilities: the Edge neighbour map `bundledPhysicalGeneralEdgeNeighbor edgeFlag shift i` is a
  bijection of the ambient space (a translation of the last coordinate, possibly followed by the
  cyclic shift), so precomposing an event with it does not change its probability
  (`eventProb_comp_bundledPhysicalGeneralEdgeNeighbor`). This turns the closeness bound of the
  case split on `assignment (nextLayer i)` at the unshifted point into the hypotheses `hclose₃` and
  `hclose₄` of the Claim 8.3 bound, which are stated along the neighbour maps.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC

noncomputable section

/-! ## The shifted Equation (3) defect polynomial -/

theorem eval_rename_cyclicShiftPerm
    {F : Type*} [CommSemiring F] {m : ℕ} (k : ℕ)
    (Q : MvPolynomial (Fin m) F) (x : Fin m → F) :
    MvPolynomial.eval x (MvPolynomial.rename (⇑(cyclicShiftPerm m k)) Q) =
      MvPolynomial.eval (rightCyclicShiftIterate k x) Q := by
  rw [MvPolynomial.eval_rename, rightCyclicShiftIterate_eq_comp_cyclicShiftPerm]

theorem rename_cyclicShiftPerm_ne_zero
    {F : Type*} [CommSemiring F] {m : ℕ} (k : ℕ)
    {Q : MvPolynomial (Fin m) F} (hQ : Q ≠ 0) :
    MvPolynomial.rename (⇑(cyclicShiftPerm m k)) Q ≠ 0 := by
  intro hzero
  exact hQ (MvPolynomial.rename_injective _ (cyclicShiftPerm m k).injective
    (by rw [hzero, map_zero]))

theorem totalDegree_rename_cyclicShiftPerm_le
    {F : Type*} [CommSemiring F] {m : ℕ} (k : ℕ)
    (Q : MvPolynomial (Fin m) F) :
    (MvPolynomial.rename (⇑(cyclicShiftPerm m k)) Q).totalDegree ≤ Q.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ Q

/-- The shifted readout of an Edge value in the paper: evaluate it at `S^{⌊i/shiftHeight⌋+1}(x)`. -/
def shiftedEdgeValue
    {F : Type*} {l n : ℕ} (shiftHeight : ℕ)
    (v : (Fin l × (Fin (n + 1) → F)) → F) :
    (Fin l × (Fin (n + 1) → F)) → F :=
  fun z => v (z.1, rightCyclicShiftIterate (z.1.1 / shiftHeight + 1) z.2)

/-- **The Equation (3) defect polynomial of the shifted rule is a renaming of the unshifted one.**

If `Q i` evaluates to the unshifted Equation (3) defect of the values `p, a, b₀, b₁`, then its
renaming along the shift permutation evaluates to the `shiftedEdgeRule` defect of the shifted
values `shiftedEdgeValue`. With `rename_cyclicShiftPerm_ne_zero` and
`totalDegree_rename_cyclicShiftPerm_le` this gives the `hpoly`, `hdeg` and `hnonzero` hypotheses of
`edgeConsistency_eventProb_le_of_mvIdentity_at` for the shifted rule. -/
theorem shiftedEdge_defect_rename
    {F : Type*} [Field F] {l n : ℕ} (shiftHeight : ℕ)
    (rule : (Fin l × (Fin (n + 1) → F)) → F → F → F → F)
    (p a b₀ b₁ : (Fin l × (Fin (n + 1) → F)) → F)
    (Q : Fin l → MvPolynomial (Fin (n + 1)) F) (i : Fin l)
    (hQ : ∀ y : Fin (n + 1) → F,
      MvPolynomial.eval y (Q i) =
        p (i, y) - rule (i, y) (a (i, y)) (b₀ (i, y)) (b₁ (i, y)))
    (x : Fin (n + 1) → F) :
    MvPolynomial.eval x
        (MvPolynomial.rename (⇑(cyclicShiftPerm (n + 1) (i.1 / shiftHeight + 1))) (Q i)) =
      shiftedEdgeValue shiftHeight p (i, x) -
        shiftedEdgeRule shiftHeight rule (i, x)
          (shiftedEdgeValue shiftHeight a (i, x))
          (shiftedEdgeValue shiftHeight b₀ (i, x))
          (shiftedEdgeValue shiftHeight b₁ (i, x)) := by
  rw [eval_rename_cyclicShiftPerm, hQ]
  rfl

/-! ## The Edge neighbour map is a bijection -/

/-- Translation of the last coordinate by `c`, as a bijection of `F^(n+1)`. -/
def lastCoordinateTranslateEquiv
    {F : Type*} [AddGroup F] {n : ℕ} (c : F) :
    (Fin (n + 1) → F) ≃ (Fin (n + 1) → F) where
  toFun x := lastCoordinateFiberPoint (lastCoordinateFiberIndex x) (x (Fin.last n) + c)
  invFun x := lastCoordinateFiberPoint (lastCoordinateFiberIndex x) (x (Fin.last n) - c)
  left_inv x := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [lastCoordinateFiberPoint]
    | cast j => simp [lastCoordinateFiberPoint, lastCoordinateFiberIndex]
  right_inv x := by
    funext j
    induction j using Fin.lastCases with
    | last => simp [lastCoordinateFiberPoint]
    | cast j => simp [lastCoordinateFiberPoint, lastCoordinateFiberIndex]

/-- The left cyclic shift of coordinates, as a bijection of `F^m` with inverse the right cyclic
shift. -/
def leftCyclicShiftEquiv {F : Type*} {m : ℕ} : (Fin m → F) ≃ (Fin m → F) where
  toFun := leftCyclicShift
  invFun := rightCyclicShift
  left_inv := rightCyclicShift_leftCyclicShift
  right_inv := leftCyclicShift_rightCyclicShift

/-- The Edge neighbour map as a bijection of the ambient space: translation of the last coordinate
by `shift i`, followed by the left cyclic shift when `edgeFlag i ≠ 0`. -/
def bundledPhysicalGeneralEdgeNeighborEquiv
    {F : Type*} [Field F] {l n : ℕ}
    (edgeFlag : Fin l → Fin 2) (shift : Fin l → F) (i : Fin l) :
    (Fin (n + 1) → F) ≃ (Fin (n + 1) → F) :=
  if edgeFlag i = 0 then lastCoordinateTranslateEquiv (shift i)
  else (lastCoordinateTranslateEquiv (shift i)).trans leftCyclicShiftEquiv

theorem bundledPhysicalGeneralEdgeNeighbor_eq_equiv
    {F : Type*} [Field F] {l n : ℕ}
    (edgeFlag : Fin l → Fin 2) (shift : Fin l → F) (i : Fin l)
    (x : Fin (n + 1) → F) :
    bundledPhysicalGeneralEdgeNeighbor edgeFlag shift i x =
      bundledPhysicalGeneralEdgeNeighborEquiv edgeFlag shift i x := by
  by_cases hflag : edgeFlag i = 0
  · simp only [bundledPhysicalGeneralEdgeNeighborEquiv, hflag]
    show bundledPhysicalAlgebraicEdgePoint (lastCoordinateFiberIndex x)
        (edgeFlag i, x (Fin.last n) + shift i) = _
    rw [hflag, bundledPhysicalAlgebraicEdgePoint_zero]
    rfl
  · have hone : edgeFlag i = 1 := by omega
    simp only [bundledPhysicalGeneralEdgeNeighborEquiv, hone]
    show bundledPhysicalAlgebraicEdgePoint (lastCoordinateFiberIndex x)
        (edgeFlag i, x (Fin.last n) + shift i) = _
    rw [hone]
    show leftCyclicShift (axisLinePoint (Fin.last n)
      (partitionAxisBase (lastCoordinateFiberIndex x)) (x (Fin.last n) + shift i)) = _
    rw [← lastCoordinateFiberPoint_eq_axisLinePoint]
    rfl

/-- **The Edge neighbour map preserves probabilities.**

The event probability of a predicate precomposed with `bundledPhysicalGeneralEdgeNeighbor` equals
its own event probability, because the neighbour map is a bijection of the ambient space. -/
theorem eventProb_comp_bundledPhysicalGeneralEdgeNeighbor
    {F : Type*} [Field F] [Fintype F] {l n : ℕ}
    (edgeFlag : Fin l → Fin 2) (shift : Fin l → F) (i : Fin l)
    (E : (Fin (n + 1) → F) → Prop) :
    Probability.eventProb (fun x : Fin (n + 1) → F =>
      E (bundledPhysicalGeneralEdgeNeighbor edgeFlag shift i x)) = Probability.eventProb E := by
  classical
  rw [show (fun x : Fin (n + 1) → F =>
      E (bundledPhysicalGeneralEdgeNeighbor edgeFlag shift i x)) =
    fun x : Fin (n + 1) → F =>
      E (bundledPhysicalGeneralEdgeNeighborEquiv edgeFlag shift i x) from
    funext fun x => by
      rw [bundledPhysicalGeneralEdgeNeighbor_eq_equiv]]
  exact eventProb_comp_equiv _ E

end

end
end PCP.BGHSV04
