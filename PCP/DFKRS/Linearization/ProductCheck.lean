import PCP.DFKRS.Linearization.MultiActiveSystem
import PCP.DFKRS.TerminalProductCheck

/-!
# Ppcp49: the constant-width product-check table at the multi-active boundary

The multi-active linearization system has three genuine residual equations.
After the coefficient replacement, one generated equation reads four values of
the selected new LDF, one value of the selected old LDF, and three values from
the tagged core assignment.  This file reindexes exactly those eight reads into
one finite quadratic table.  It is a local source-table theorem; it does not
claim to construct the preceding HPS reader from an arbitrary quadratic system.
-/

namespace PCP
namespace DFKRS

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section MultiLinearizationProductCheck

variable {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]

/-! ### The finite global variable table -/

abbrev sumcheckCoefficientCurveMultiLinearizationProductTarget
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) : RestrictedEqSystem F :=
  sumcheckCoefficientCurveMultiLinearizationGlobalSystem H S Y activeNode
    kappa T hcard hD hwindow

abbrev sumcheckCoefficientCurveMultiLinearizationProductVariable
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :=
  (Σ i : (sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
      activeNode kappa T hcard hD hwindow).ActIdx,
      Fin ((sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
        activeNode kappa T hcard hD hwindow).activeDomain i).dim → F) ⊕
    (sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
      activeNode kappa T hcard hD hwindow).CoreIdx

instance sumcheckCoefficientCurveMultiLinearizationProductVariable_fintype
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    Fintype (sumcheckCoefficientCurveMultiLinearizationProductVariable H S Y
      activeNode kappa T hcard hD hwindow) := by
  letI : Fintype
      (sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y activeNode
        kappa T hcard hD hwindow).ActIdx := by
    change Fintype
      (Sum (sumcheckCoefficientEquationIndex (F := F) n OldEq)
        (sumcheckCoefficientEquationIndex (F := F) n OldEq))
    infer_instance
  letI : Fintype
      (sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y activeNode
        kappa T hcard hD hwindow).CoreIdx := by
    change Fintype
      (SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
    infer_instance
  unfold sumcheckCoefficientCurveMultiLinearizationProductVariable
  infer_instance

def sumcheckCoefficientCurveMultiLinearizationProductVariableValue
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (active : ∀ i : (sumcheckCoefficientCurveMultiLinearizationProductTarget
      H S Y activeNode kappa T hcard hD hwindow).ActIdx,
      LDF F
        ((sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
          activeNode kappa T hcard hD hwindow).activeDomain i).dim
        ((sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
          activeNode kappa T hcard hD hwindow).activeDomain i).upperDeg)
    (core : (sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
      activeNode kappa T hcard hD hwindow).CoreIdx → F) :
    sumcheckCoefficientCurveMultiLinearizationProductVariable H S Y activeNode
      kappa T hcard hD hwindow → F
  | Sum.inl ⟨i, x⟩ => (active i).eval x
  | Sum.inr q => core q

/-! ### The eight local reads -/

def sumcheckCoefficientCurveMultiLinearizationProductVarMap
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (p : (((sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
      (Fin 2 → F)) × linearizationConjunctionIndex T) × (Fin 3 → F))
    (i : Fin 8) :
    sumcheckCoefficientCurveMultiLinearizationProductVariable H S Y activeNode
      kappa T hcard hD hwindow := by
  classical
  rcases p with ⟨⟨⟨⟨e, t⟩, lambda⟩, ⟨x, y, tau⟩⟩, _rho⟩
  refine Fin.cases ?_ ?_ i
  · exact Sum.inl ⟨Sum.inr e,
      linearizationActivePoint T hD
        (sumcheckCoefficientCurveActiveCoefficient H S e.2 t lambda)⟩
  · intro i
    refine Fin.cases ?_ ?_ i
    · exact Sum.inl ⟨Sum.inr e, linearizationBasisPoint T x⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact Sum.inl ⟨Sum.inr e, fun j => tau * y j⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · exact Sum.inl ⟨Sum.inr e, y⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact Sum.inl ⟨Sum.inl e,
              fun j => MvPolynomial.eval (fun _ : Fin 1 => x)
                (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T
                  hcard j)⟩
          · intro i
            refine Fin.cases ?_ ?_ i
            · exact Sum.inr (Sum.inl ((e, t), Sum.inl ()))
            · intro i
              refine Fin.cases ?_ ?_ i
              · exact Sum.inr (Sum.inl ((e, t), Sum.inr ()))
              · intro i
                refine Fin.cases ?_ ?_ i
                · exact Sum.inr (Sum.inr e.1.1)
                · intro i
                  exact Fin.elim0 i

def sumcheckCoefficientCurveMultiLinearizationProductQuadratic
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (p : (((sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
      (Fin 2 → F)) × linearizationConjunctionIndex T) × (Fin 3 → F)) :
    FiniteQuadratic (F := F) 8 := by
  classical
  rcases p with ⟨⟨⟨⟨e, t⟩, lambda⟩, ⟨x, y, tau⟩⟩, rho⟩
  let sharedCoeff : F :=
    lambda 0 * e.2 SumcheckEquationTag.leaf *
      (sumcheckKappaLDF H (kappa e.1.1)).eval e.1.2
  let oldCoeff : F := lambda 1
  let coreCoeff : F := lambda 0 * e.2 SumcheckEquationTag.root
  exact
    { cst := 0
      lin := fun i =>
        if i = 0 then rho 0
        else if i = 1 then rho 1
        else if i = 2 then rho 2
        else if i = 3 then -(rho 2 * tau)
        else if i = 4 then -rho 1
        else if i = 5 then -(rho 0 * sharedCoeff)
        else if i = 6 then -(rho 0 * oldCoeff)
        else -(rho 0 * coreCoeff)
      quad := fun _ _ => 0 }

/-! ### The exact eight-read evaluation identity -/

theorem sumcheckCoefficientCurveGlobalCoreLinearForm_eval_eq_three_reads
    (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (t : F) (coeff : SumcheckEquationTag (n + 1) → F)
    (lambda : Fin 2 → F)
    (core : SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq → F) :
    (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa e t coeff lambda).eval
        core =
      (lambda 0 * coeff SumcheckEquationTag.leaf *
          (sumcheckKappaLDF H (kappa e.1.1)).eval e.1.2) *
          core (Sum.inl ((e, t), Sum.inl ())) +
        lambda 1 * core (Sum.inl ((e, t), Sum.inr ())) +
        (lambda 0 * coeff SumcheckEquationTag.root) *
          core (Sum.inr e.1.1) := by
  classical
  unfold sumcheckCoefficientCurveGlobalCoreLinearForm
  rw [LinearForm.mapEmbedding_eval]
  have hshared :
      sumcheckCoefficientCurveCoreReadEmbedding e t
          (Sum.inl (Sum.inl ())) =
        (Sum.inl ((e, t), Sum.inl ()) :
          SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq) := rfl
  have hold :
      sumcheckCoefficientCurveCoreReadEmbedding e t
          (Sum.inl (Sum.inr ())) =
        (Sum.inl ((e, t), Sum.inr ()) :
          SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq) := rfl
  have hcore :
      sumcheckCoefficientCurveCoreReadEmbedding e t (Sum.inr e.1.1) =
        (Sum.inr e.1.1 :
          SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq) := rfl
  simp [sumcheckCoefficientCurveCoreLinearForm,
    LinearForm.eval, Fintype.sum_sum_type, hshared, hold, hcore]

theorem sumcheckCoefficientCurveMultiLinearizationProductQuadratic_eval
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (p : (((sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
      (Fin 2 → F)) × linearizationConjunctionIndex T) × (Fin 3 → F))
    (active : ∀ i : (sumcheckCoefficientCurveMultiLinearizationProductTarget
      H S Y activeNode kappa T hcard hD hwindow).ActIdx,
      LDF F
        ((sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
          activeNode kappa T hcard hD hwindow).activeDomain i).dim
        ((sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
          activeNode kappa T hcard hD hwindow).activeDomain i).upperDeg)
    (core : (sumcheckCoefficientCurveMultiLinearizationProductTarget H S Y
      activeNode kappa T hcard hD hwindow).CoreIdx → F) :
    (sumcheckCoefficientCurveMultiLinearizationProductQuadratic H S Y
      activeNode kappa T hcard hD hwindow p).eval
        (fun i =>
          sumcheckCoefficientCurveMultiLinearizationProductVariableValue H S Y
            activeNode kappa T hcard hD hwindow active core
            (sumcheckCoefficientCurveMultiLinearizationProductVarMap H S Y
              activeNode kappa T hcard hD hwindow p i)) =
      (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
        activeNode kappa T hcard hD hwindow).evalEq p active core := by
  classical
  rcases p with ⟨⟨⟨⟨e, t⟩, lambda⟩, ⟨x, y, tau⟩⟩, rho⟩
  change _ =
    ∑ tag : Fin 3, rho tag *
      (sumcheckCoefficientCurveMultiLinearizationConjunctionSystem H S Y
        activeNode kappa T hcard hD hwindow).evalResidual
        (((e, t), lambda), (x, y, tau)) tag active core
  have hcore := sumcheckCoefficientCurveGlobalCoreLinearForm_eval_eq_three_reads
    H kappa e t e.2 lambda core
  simp [sumcheckCoefficientCurveMultiLinearizationProductQuadratic,
    sumcheckCoefficientCurveMultiLinearizationProductVarMap,
    sumcheckCoefficientCurveMultiLinearizationProductVariableValue,
    FiniteQuadratic.eval, Fin.sum_univ_succ,
    sumcheckCoefficientCurveMultiLinearizationConjunctionSystem,
    multiLinearizationConjunctionSystem, hcore]
  simp only [sub_eq_add_neg, mul_add, mul_neg, mul_assoc, add_assoc]
  have reorder (a b c d e f g h : F) :
      a + (b + (c + (d + (e + (-f + (-g + -h)))))) =
        a + (-(f + (g + h)) + (b + (e + (c + d)))) := by abel
  exact reorder _ _ _ _ _ _ _ _

/-! ### The ProductCheckInput -/

noncomputable def sumcheckCoefficientCurveMultiLinearizationProductCheckInput
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    {d : ℕ} (xPt : sumcheckCoefficientCurveMultiLinearizationProductVariable
      H S Y activeNode kappa T hcard hD hwindow → (Fin d → F))
    (xI : Fin d → F) :
    ProductCheckInput F (Fintype.card
      (sumcheckCoefficientCurveMultiLinearizationProductVariable H S Y
        activeNode kappa T hcard hD hwindow)) :=
  finiteQuadraticFamilyProductCheckInput xPt xI
    (sumcheckCoefficientCurveMultiLinearizationProductVarMap H S Y activeNode
      kappa T hcard hD hwindow)
    (sumcheckCoefficientCurveMultiLinearizationProductQuadratic H S Y activeNode
      kappa T hcard hD hwindow)

@[simp] theorem sumcheckCoefficientCurveMultiLinearizationProductCheckInput_queryArity
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    {d : ℕ} (xPt : sumcheckCoefficientCurveMultiLinearizationProductVariable
      H S Y activeNode kappa T hcard hD hwindow → (Fin d → F))
    (xI : Fin d → F) :
    (sumcheckCoefficientCurveMultiLinearizationProductCheckInput H S Y
      activeNode kappa T hcard hD hwindow xPt xI).queryArity = 8 := by
  simp [sumcheckCoefficientCurveMultiLinearizationProductCheckInput,
    finiteQuadraticFamilyProductCheckInput]

end MultiLinearizationProductCheck

end
end DFKRS
end PCP
