import PCP.BGHSV04.Bundle.Physical.Verifier

/-!
# Realizable field views on the bundled query carrier

Each logical query reads one coordinate of one physical bundle. A field view
can be realized by physical bundles exactly when queries sharing an address
give equal answers. In particular, the two successor reads on an edge can
share an address at translated line parameters.
-/

namespace PCP.BGHSV04

noncomputable section

variable {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
variable {l n h : ℕ}

/-- The physical occurrence and bundle coordinate read by a logical query. -/
def bundledPhysicalAlgebraicReadAddress
    (pivot : Y → Fin (n + 1)) (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot) :
    algebraicQuerySlot F l n h →
      bundledPhysicalAlgebraicQuerySlot F h × proofOracleSlot l (n + 1)
  | Sum.inl (Sum.inl (i, t)) => (Sum.inl t, assignmentSlot i)
  | Sum.inl (Sum.inr (i, j, b, t)) => (Sum.inl t, constraintSlot i j b)
  | Sum.inr (Sum.inl (i, k, t)) =>
      (Sum.inr (Sum.inl (bundledPhysicalEdgeSlotIndex edgeFlag edgeNudge i t k)),
        bundledPhysicalAlgebraicEdgeSlot nextLayer i k)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl (side, t)))) =>
      let stage := if side = 0 then r.zeroLine.1.succ else r.zeroLine.1.castSucc
      (Sum.inr (Sum.inr (Sum.inl (Sum.inl t))),
        constraintSlot r.zeroLine.2.1 stage r.zeroLine.2.2.1)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr k))) =>
      (Sum.inr (Sum.inr (Sum.inl (Sum.inr k))),
        constraintSlot r.zeroLine.2.1 r.zeroLine.1.castSucc r.zeroLine.2.2.1)
  | Sum.inr (Sum.inr (Sum.inr (i, b, t))) =>
      (Sum.inr (Sum.inr (Sum.inr t)), constraintSlot i (Fin.last (n + 1)) b)

theorem bundledPhysicalAlgebraicFieldView_eq_readAddress
    (pivot : Y → Fin (n + 1)) (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalAlgebraicQuerySlot F h → bundledProofAlphabet F l (n + 1))
    (q : algebraicQuerySlot F l n h) :
    bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view q =
      let addr := bundledPhysicalAlgebraicReadAddress pivot nextLayer edgeFlag edgeNudge r q
      view addr.1 addr.2 := by
  rcases q with ((⟨i, t⟩ | ⟨i, j, b, t⟩) | (⟨i, k, t⟩ | ((⟨side, t⟩ | k) | ⟨i, b, t⟩))) <;> rfl

/-- A logical view is realizable exactly when it is constant on read-address fibers. -/
theorem exists_bundledPhysicalAlgebraicFieldView_iff
    (pivot : Y → Fin (n + 1)) (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (fieldView : algebraicQuerySlot F l n h → F) :
    (∃ view : bundledPhysicalAlgebraicQuerySlot F h → bundledProofAlphabet F l (n + 1),
      bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view = fieldView) ↔
    fieldView.FactorsThrough
      (bundledPhysicalAlgebraicReadAddress pivot nextLayer edgeFlag edgeNudge r) := by
  constructor
  · rintro ⟨view, rfl⟩ q q' hq
    simp only [bundledPhysicalAlgebraicFieldView_eq_readAddress, hq]
  · intro hfactor
    obtain ⟨w, hw⟩ := (Function.factorsThrough_iff fieldView).mp hfactor
    refine ⟨fun q s => w (q, s), ?_⟩
    funext q
    rw [bundledPhysicalAlgebraicFieldView_eq_readAddress, congrFun hw q]
    rfl

/-- The two successor slots read equal values at line parameters differing
by the edge nudge. -/
theorem bundledPhysicalAlgebraicFieldView_successor_eq
    (pivot : Y → Fin (n + 1)) (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot)
    (view : bundledPhysicalAlgebraicQuerySlot F h → bundledProofAlphabet F l (n + 1))
    (i : Fin l) (t : F) :
    bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view
        (Sum.inr (Sum.inl (i, 3, t + edgeNudge i))) =
      bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view
        (Sum.inr (Sum.inl (i, 4, t))) := rfl

/-- With an edge component present, some logical views cannot be lifted
to physical bundles. -/
theorem bundledPhysicalAlgebraicFieldView_not_surjective
    (pivot : Y → Fin (n + 1)) (nextLayer : Fin l → Fin l)
    (edgeFlag : Fin l → Fin 2) (edgeNudge : Fin l → F)
    (r : AlgebraicTestRandom F Y l n h pivot) (i : Fin l) :
    ¬ Function.Surjective (bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r) := by
  classical
  let q₃ : algebraicQuerySlot F l n h := Sum.inr (Sum.inl (i, 3, 0 + edgeNudge i))
  let q₄ : algebraicQuerySlot F l n h := Sum.inr (Sum.inl (i, 4, 0))
  have hne : q₄ ≠ q₃ := by
    intro hq
    have hslots := (Sum.inl.inj (Sum.inr.inj hq))
    exact (by decide : (4 : Fin 5) ≠ 3) (congrArg (fun z => z.2.1) hslots)
  intro hsurj
  obtain ⟨view, hview⟩ := hsurj (fun q => if q = q₃ then 0 else 1)
  have he := bundledPhysicalAlgebraicFieldView_successor_eq
    pivot nextLayer edgeFlag edgeNudge r view i 0
  change bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view q₃ =
    bundledPhysicalAlgebraicFieldView pivot nextLayer edgeFlag edgeNudge r view q₄ at he
  simp [hview, hne] at he

end

end PCP.BGHSV04
