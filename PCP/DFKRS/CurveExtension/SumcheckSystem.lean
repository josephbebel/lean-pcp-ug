import PCP.DFKRS.CurveExtension.Sumcheck

/-!
# DFKRS §5.8: curve extension of the arithmetization coefficient family

In Dinur–Fischer–Kindler–Raz–Safra (DFKRS), the coefficient equations produced by the
arithmetization of §5.7 are indexed by an old equation, its leaf point, and a full residual
coefficient vector.  This file applies the shared-active curve extension of
`PCP.DFKRS.CurveExtension.SharedSystem` to that family.  The shared old low-degree function
(`LDF`) and the original core are kept; the equation-specific sum-check LDF is the only old
active component substituted along the curve.  The main results are completeness
(`sumcheckCoefficientCurveGlobalSystem_complete_of_sumcheck`), soundness
(`sumcheckCoefficientCurveGlobalSystem_restriction`), and the passage to the full-coefficient
system of Proposition 3.7 (`sumcheckCoefficientCurveFullCoeffSystem_satFrac_le`).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section CoefficientCurve

variable {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]

/-! ### The coefficient equation index and source system -/

/-- The complete equation index of the full-coefficient arithmetization system. -/
abbrev sumcheckCoefficientEquationIndex (n : ℕ) (OldEq : Type) :=
  (OldEq × (Fin (n + 1) → F)) × (SumcheckEquationTag (n + 1) → F)

/-- The §5.8 source system obtained by applying the curve representation to
each full coefficient equation of the §5.7 system. -/
noncomputable def sumcheckCoefficientCurveSourceSystem
    {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    RestrictedEqSystem F :=
  sharedCurveExtensionSourceSystem
    (OldEq := sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (CoreIdx := OldEq)
    (sumcheckDomain (F := F) (n + 1) s r hsourceWindow)
    (sumcheckDomain (F := F) ((n + 1) + 1)
      (2 * (n + 1) * s) r hwindow)
    (fun e shared core =>
      sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
        shared (core e.1.1))
    (fun e => sumcheckCoefficientActivePoint H nodes hd e.1.2)

instance sumcheckCoefficientCurveSourceSystem_eqIdxFintype
    {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    Fintype (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
      hsourceWindow hwindow).EqIdx := by
  change Fintype (sumcheckCoefficientEquationIndex (F := F) n OldEq)
  infer_instance

instance sumcheckCoefficientCurveSourceSystem_eqIdxNonempty
    {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    Nonempty (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
      hsourceWindow hwindow).EqIdx := by
  change Nonempty (sumcheckCoefficientEquationIndex (F := F) n OldEq)
  infer_instance

/-- The assignment of the curve-extension source system induced by an assignment of the
coefficient system.  The source index is `(equation, leaf point, coefficient vector)`, so
the old equation-specific LDF is read from its first component. -/
def sumcheckCoefficientCurveSourceAssignment
    {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (a : (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa nodes hd
      hsourceWindow hwindow).Assignment) :
    (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
      hsourceWindow hwindow).Assignment :=
  { active := fun i =>
      match i with
      | Sum.inl _ => a.active (Sum.inl ())
      | Sum.inr e => a.active (Sum.inr e.1.1)
    core := a.core }

/-! ### Exact source evaluation -/

theorem sumcheckCoefficientCurveSourceSystem_evalEq_eq
    {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (a : (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa nodes hd
      hsourceWindow hwindow).Assignment)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) :
    (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
      hsourceWindow hwindow).evalEq e
        (sumcheckCoefficientCurveSourceAssignment H kappa nodes hd
          hsourceWindow hwindow a).active
        (sumcheckCoefficientCurveSourceAssignment H kappa nodes hd
          hsourceWindow hwindow a).core =
      (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa nodes hd
        hsourceWindow hwindow).evalEq e a.active a.core := by
  rcases e with ⟨⟨e, x⟩, coeff⟩
  change MvPolynomial.eval
      (fun j => (a.active (Sum.inr e)).eval
        (sumcheckCoefficientActivePoint H nodes hd x j))
      (sumcheckCoefficientPolynomial H (kappa e) x coeff
        (a.active (Sum.inl ())) (a.core e)) =
    ∑ tag, coeff tag * sumcheckEquationValue H (kappa e) nodes hd tag x
      (a.active (Sum.inr e)) (fun c =>
        match c with
        | Sum.inl _ => a.core e
        | Sum.inr y => (a.active (Sum.inl ())).eval y)
  exact sumcheckCoefficientPolynomial_eval_eq H (kappa e) nodes hd x coeff
    (a.active (Sum.inl ())) (a.core e) (a.active (Sum.inr e))
    (fun c =>
      match c with
        | Sum.inl _ => a.core e
        | Sum.inr y => (a.active (Sum.inl ())).eval y) (by
          funext c
          cases c <;> rfl)

theorem sumcheckCoefficientCurveSourceSystem_satFrac_eq
    {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (a : (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa nodes hd
      hsourceWindow hwindow).Assignment) :
    (sumcheckCoefficientCurveSourceAssignment H kappa nodes hd
      hsourceWindow hwindow a).satFrac = a.satFrac := by
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcard : Fintype.card
        (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
          hsourceWindow hwindow).EqIdx =
      Fintype.card
        (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa nodes hd
          hsourceWindow hwindow).EqIdx := by
    change Fintype.card (sumcheckCoefficientEquationIndex (F := F) n OldEq) =
      Fintype.card (sumcheckCoefficientEquationIndex (F := F) n OldEq)
    rfl
  rw [hcard]
  split_ifs with h
  · rfl
  · congr 1
    apply congrArg Nat.cast
    apply congrArg Finset.card
    apply Finset.filter_congr
    intro e _
    rw [sumcheckCoefficientCurveSourceSystem_evalEq_eq
      H kappa nodes hd hsourceWindow hwindow a e]

/-! ### The target conjunction system -/

/-- The §5.8 target for the arithmetization coefficient family.  It retains
the shared old LDF and one old sum-check LDF for each coefficient equation,
and adds one curve LDF for each such equation. -/
noncomputable def sumcheckCoefficientCurveGlobalSystem
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew) : RestrictedEqSystem F :=
  sharedCurveExtensionGlobalSystem
    (sumcheckDomain (F := F) (n + 1) s r hsourceWindow)
    (sumcheckDomain (F := F) ((n + 1) + 1)
      (2 * (n + 1) * s) r hwindow)
    S H Y
    (fun e shared core =>
      sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
        shared (core e.1.1))
    activeNode
    Gamma hnewWindow

/-! ### The two-residual conjunction before Proposition 3.7 -/

/-- The curve-extension conjunction system: at each `(e, x)` it has two residual equations,
the encoded coefficient equation and the curve-verifier equation.  The full-coefficient
replacement of Proposition 3.7 takes these two residuals separately.
-/
noncomputable abbrev sumcheckCoefficientCurveConjunctionSystem
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew) : RestrictedConjunctionSystem (F := F) where
  ActIdx := (sumcheckCoefficientCurveGlobalSystem H kappa
    hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ActIdx
  activeDomain := (sumcheckCoefficientCurveGlobalSystem H kappa
    hsourceWindow hwindow S Y activeNode Gamma hnewWindow).activeDomain
  CoreIdx := OldEq
  ConjIdx := sumcheckCoefficientEquationIndex (F := F) n OldEq × F
  ResidualIdx := Fin 2
  evalResidual := fun p tag active core =>
    let shared : LDF F (n + 1) r := by
      simpa only [sumcheckCoefficientCurveGlobalSystem,
        sharedCurveExtensionGlobalSystem, sumcheckDomain,
        curveExtensionDomain] using active (Sum.inl ())
    let old : LDF F ((n + 1) + 1) r := by
      simpa only [sumcheckCoefficientCurveGlobalSystem,
        sharedCurveExtensionGlobalSystem, sumcheckDomain,
        curveExtensionDomain] using
        active (Sum.inr (Sum.inl p.1))
    let new : LDF F k rNew := by
      simpa only [sumcheckCoefficientCurveGlobalSystem,
        sharedCurveExtensionGlobalSystem, sumcheckDomain,
        curveExtensionDomain] using
        active (Sum.inr (Sum.inr p.1))
    if tag = 0 then
      MvPolynomial.eval
        (fun j => new.eval
          (curveExtensionFieldEmbedding Y (activeNode p.1 j)))
        (sumcheckCoefficientPolynomial H (kappa p.1.1.1)
          p.1.1.2 p.1.2 shared (core p.1.1.1))
    else
      (∑ i : S, curveInterpolationCoefficient S p.2 i *
        new.eval
          (curveExtensionFieldEmbedding Y i)) -
        old.eval
          (fun j => MvPolynomial.eval
            (fun _ : Fin 1 => p.2) (Gamma p.1 j))
  activeDep := fun _ tag => if tag = 0 then
    Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)
    else S.card + 1
  coreDep := fun _ tag => if tag = 0 then 1 else 0

instance sumcheckCoefficientCurveConjunctionSystem_conjFintype
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew) :
    Fintype (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ConjIdx := by
  dsimp [sumcheckCoefficientCurveConjunctionSystem]
  infer_instance

instance sumcheckCoefficientCurveConjunctionSystem_conjNonempty
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew) :
    Nonempty (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ConjIdx := by
  dsimp [sumcheckCoefficientCurveConjunctionSystem]
  infer_instance

@[simp] theorem sumcheckCoefficientCurveConjunctionSystem_fullySat_iff
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (active : ∀ i :
      (sumcheckCoefficientCurveConjunctionSystem H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ActIdx,
      LDF F ((sumcheckCoefficientCurveConjunctionSystem H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow).activeDomain i).dim
        ((sumcheckCoefficientCurveConjunctionSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).activeDomain i).upperDeg)
    (core : OldEq → F)
    (p : (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ConjIdx) :
    (∀ tag, (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).evalResidual
        p tag active core = 0) ↔
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (sumcheckCoefficientPolynomial H (kappa p.1.1.1)
          p.1.1.2 p.1.2 (active (Sum.inl ())) (core p.1.1.1))
        (active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
        (active (Sum.inr (Sum.inr p.1))) p.2 := by
  constructor
  · intro h
    have hzero := h (0 : Fin 2)
    have hone := h (1 : Fin 2)
    change MvPolynomial.eval
        (fun j => (active (Sum.inr (Sum.inr p.1))).eval
          (curveExtensionFieldEmbedding Y (activeNode p.1 j)))
        (sumcheckCoefficientPolynomial H (kappa p.1.1.1)
          p.1.1.2 p.1.2 (active (Sum.inl ())) (core p.1.1.1)) = 0 at hzero
    change (∑ i : S, curveInterpolationCoefficient S p.2 i *
        (active (Sum.inr (Sum.inr p.1))).eval
          (curveExtensionFieldEmbedding Y i)) -
        (active (Sum.inr (Sum.inl p.1))).eval
          (fun j => MvPolynomial.eval (fun _ : Fin 1 => p.2) (Gamma p.1 j)) = 0 at hone
    exact ⟨hzero, sub_eq_zero.mp hone⟩
  · rintro ⟨hzero, hone⟩ tag
    fin_cases tag
    · exact hzero
    · exact sub_eq_zero.mpr hone

instance sumcheckCoefficientCurveGlobalSystem_eqIdxFintype
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew) :
    Fintype (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).EqIdx := by
  change Fintype (sumcheckCoefficientEquationIndex (F := F) n OldEq × F)
  infer_instance

instance sumcheckCoefficientCurveGlobalSystem_eqIdxNonempty
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew) :
    Nonempty (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).EqIdx := by
  change Nonempty (sumcheckCoefficientEquationIndex (F := F) n OldEq × F)
  infer_instance

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sumcheckCoefficientCurveGlobalSystem_evalEq_eq_zero_iff
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq × F)
    (a : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).evalEq e
        a.active a.core = 0 ↔
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode e.1)
        (sumcheckCoefficientPolynomial H (kappa e.1.1.1) e.1.1.2 e.1.2
          (a.active (Sum.inl ())) (a.core e.1.1.1))
        (a.active (Sum.inr (Sum.inl e.1))) (Gamma e.1)
        (a.active (Sum.inr (Sum.inr e.1))) e.2 := by
  classical
  change (if curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode e.1)
      (sumcheckCoefficientPolynomial H (kappa e.1.1.1) e.1.1.2 e.1.2
        (a.active (Sum.inl ())) (a.core e.1.1.1))
      (a.active (Sum.inr (Sum.inl e.1))) (Gamma e.1)
      (a.active (Sum.inr (Sum.inr e.1))) e.2 then
      (0 : F) else 1) = 0 ↔ _
  by_cases hp : curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode e.1)
      (sumcheckCoefficientPolynomial H (kappa e.1.1.1) e.1.1.2 e.1.2
        (a.active (Sum.inl ())) (a.core e.1.1.1))
      (a.active (Sum.inr (Sum.inl e.1))) (Gamma e.1)
      (a.active (Sum.inr (Sum.inr e.1))) e.2
  · simp [hp]
  · simp [hp]

/-! ### Target satisfaction fractions as event probabilities -/

theorem sumcheckCoefficientCurveGlobalSystem_satFrac_eq_eventProb
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    a.satFrac = Probability.eventProb (fun e :
        sumcheckCoefficientEquationIndex (F := F) n OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode e.1)
        (sumcheckCoefficientPolynomial H (kappa e.1.1.1) e.1.1.2 e.1.2
          (a.active (Sum.inl ())) (a.core e.1.1.1))
        (a.active (Sum.inr (Sum.inl e.1))) (Gamma e.1)
        (a.active (Sum.inr (Sum.inr e.1))) e.2) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
        (sumcheckCoefficientCurveGlobalSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).EqIdx =
      Fintype.card (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) := by
    rfl
  have hne : Fintype.card
        (sumcheckCoefficientCurveGlobalSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  exact sumcheckCoefficientCurveGlobalSystem_evalEq_eq_zero_iff
    H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow e a

theorem sumcheckCoefficientCurveGlobalSystem_satFrac_eq_fiberAvg
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    a.satFrac = Probability.avg (fun e : sumcheckCoefficientEquationIndex (F := F) n OldEq =>
      Probability.eventProb (fun x : F =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode e)
          (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
            (a.active (Sum.inl ())) (a.core e.1.1))
          (a.active (Sum.inr (Sum.inl e))) (Gamma e)
          (a.active (Sum.inr (Sum.inr e))) x)) := by
  rw [sumcheckCoefficientCurveGlobalSystem_satFrac_eq_eventProb
    H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow a]
  rw [Probability.eventProb_prod_eq_avg_right]

/-! ### Source assignment and honest extension -/

/-- Forget the curve LDFs and retain the shared and equation-specific
sum-check LDFs, as an assignment of the source system `sumcheckCoefficientCurveSourceSystem`. -/
def sumcheckCoefficientCurveGlobalSystem_sourceAssignment
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
      hsourceWindow hwindow).Assignment :=
  { active := fun i =>
      match i with
      | Sum.inl _ => a.active (Sum.inl ())
      | Sum.inr e => a.active (Sum.inr (Sum.inl e))
    core := a.core }

/-- **Completeness from the coefficient system.**  If an assignment of the §5.7 coefficient
system satisfies all its equations, `S` is nonempty, and the curves have degree `≤ D` with
`r * D ≤ |S| - 1` and pass through the coefficient active points at the active nodes, then the
curve-extension system has an assignment satisfying all its equations. -/
theorem sumcheckCoefficientCurveGlobalSystem_complete
    {n s r k sNew rNew D : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (hS : S.Nonempty) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hGamma : ∀ (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (i : Fin ((n + 1) + 1)), (Gamma e i).totalDegree ≤ D)
    (hdegree : r * D ≤ S.card - 1)
    (hGammaNode : ∀ (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (j : Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)))
      (i : Fin ((n + 1) + 1)),
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode e j : F))
        (Gamma e i) = sumcheckCoefficientActivePoint H nodes hd e.1.2 j i)
    (hnewWindow : sNew ≤ rNew)
    (hgrid : k * (H.card - 1) ≤ sNew)
    (a : (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa
      nodes hd hsourceWindow hwindow).Assignment)
    (hsource : ∀ e : sumcheckCoefficientEquationIndex (F := F) n OldEq,
      (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa
        nodes hd hsourceWindow hwindow).evalEq e a.active a.core = 0) :
    ∃ a' : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment,
      a'.satFrac = 1 := by
  let old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r := fun e => a.active (Sum.inr e.1.1)
  have hpoly : ∀ e : sumcheckCoefficientEquationIndex (F := F) n OldEq,
      MvPolynomial.eval
        (fun j => (old e).eval
          (sumcheckCoefficientActivePoint H nodes hd e.1.2 j))
        (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
          (a.active (Sum.inl ())) (a.core e.1.1)) = 0 := by
    intro e
    have he := sumcheckCoefficientCurveSourceSystem_evalEq_eq
      H kappa nodes hd hsourceWindow hwindow a e
    have he0 :
        (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
          hsourceWindow hwindow).evalEq e
            (sumcheckCoefficientCurveSourceAssignment H kappa nodes hd
              hsourceWindow hwindow a).active
            (sumcheckCoefficientCurveSourceAssignment H kappa nodes hd
              hsourceWindow hwindow a).core = 0 :=
      he.trans (hsource e)
    change MvPolynomial.eval
        (fun j => (a.active (Sum.inr e.1.1)).eval
          (sumcheckCoefficientActivePoint H nodes hd e.1.2 j))
        (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
          (a.active (Sum.inl ())) (a.core e.1.1)) = 0 at he0
    exact he0
  simpa only [sumcheckCoefficientCurveGlobalSystem] using
    (sharedCurveExtensionGlobalSystem_complete
      (OldEq := sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (CoreIdx := OldEq)
      (sumcheckDomain (F := F) (n + 1) s r hsourceWindow)
      (sumcheckDomain (F := F) ((n + 1) + 1)
        (2 * (n + 1) * s) r hwindow)
      S hS H Y
      (fun e shared core =>
        sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
          shared (core e.1.1))
      activeNode
      (fun e => sumcheckCoefficientActivePoint H nodes hd e.1.2)
      Gamma
      (a.active (Sum.inl ())) old a.core
      hGamma hdegree hGammaNode hpoly hnewWindow hgrid)

/-- **Completeness from a good sum-check source.**  If an LDF `E` of degree `≤ s` satisfies
every condensed equation `rhs e = ∑ y, κ_e(y) E(y)` and the degree conditions hold, the
curve-extension system has an assignment satisfying all its equations. -/
theorem sumcheckCoefficientCurveGlobalSystem_complete_of_sumcheck
    {n s r k sNew rNew D : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hnodes : Function.Injective nodes)
    (hd : 0 < n + 1) (hsourceWindow : s ≤ r)
    (hwindow : 2 * (n + 1) * s ≤ r)
    (E : LDF F (n + 1) s) (rhs : OldEq → F)
    (hEq : ∀ e : OldEq, rhs e =
      ∑ y : Fin (n + 1) → H, kappa e y * E.eval
        (DHK.ReedMuller.LDE.GridPoint.val y))
    (hfit : (n + 1) * (H.card - 1) + s + ((n + 1) - 1) ≤ r)
    (S : Finset F) (hS : S.Nonempty) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hGamma : ∀ (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (i : Fin ((n + 1) + 1)), (Gamma e i).totalDegree ≤ D)
    (hdegree : r * D ≤ S.card - 1)
    (hGammaNode : ∀ (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (j : Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)))
      (i : Fin ((n + 1) + 1)),
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode e j : F))
        (Gamma e i) = sumcheckCoefficientActivePoint H nodes hd e.1.2 j i)
    (hnewWindow : sNew ≤ rNew)
    (hgrid : k * (H.card - 1) ≤ sNew) :
    ∃ a' : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment,
      a'.satFrac = 1 := by
  obtain ⟨b, hb⟩ := sumcheckGlobalSystem_complete
    H kappa nodes hnodes hd hsourceWindow hwindow E rhs hEq hfit
  obtain ⟨_, hfull⟩ := satFrac_eq_one_elim b hb
  have hconj : ∀ p : OldEq × (Fin (n + 1) → F),
      sumcheckGlobalConjunctionSatisfied H kappa nodes hd
        (b.active (Sum.inl ())) (fun e => b.active (Sum.inr e)) b.core
        p.1 p.2 := by
    intro p
    exact (sumcheckGlobalSystem_evalEq_eq_zero_iff
      H kappa nodes hd hsourceWindow hwindow p b).mp (hfull p)
  have hcoeff : ∀ e : sumcheckCoefficientEquationIndex (F := F) n OldEq,
      (RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem H kappa
        nodes hd hsourceWindow hwindow).evalEq e b.active b.core = 0 :=
    RestrictedConjunctionSystem.sumcheckGlobalCoefficientSystem_complete
      H kappa nodes hd hsourceWindow hwindow b.active b.core hconj
  exact sumcheckCoefficientCurveGlobalSystem_complete
    H kappa nodes hd hsourceWindow hwindow S hS Y activeNode Gamma hGamma
    hdegree hGammaNode hnewWindow hgrid
    { active := b.active, core := b.core } hcoeff

/-- **Soundness.**  If `R/|F| < η`, where `R` bounds `|S| - 1` and the degree `r * D` of the
curve restrictions, and an assignment of the curve-extension system satisfies more than a `γ`
fraction of its equations, then the retained old assignment
(`sumcheckCoefficientCurveGlobalSystem_sourceAssignment`) satisfies more than a `γ - η`
fraction of the equations of the source system `sumcheckCoefficientCurveSourceSystem`. -/
theorem sumcheckCoefficientCurveGlobalSystem_restriction
    {n s r k sNew rNew D R : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hGamma : ∀ (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (i : Fin ((n + 1) + 1)), (Gamma e i).totalDegree ≤ D)
    (hGammaNode : ∀ (e : sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (j : Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)))
      (i : Fin ((n + 1) + 1)),
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode e j : F))
        (Gamma e i) = sumcheckCoefficientActivePoint H nodes hd e.1.2 j i)
    (hinterpolation : S.card - 1 ≤ R)
    (hcomposition : r * D ≤ R)
    {eta gamma : ℝ} (heta : 0 < eta)
    (hthreshold : (R : ℝ) / (Fintype.card F : ℝ) < eta)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma
      hnewWindow).Assignment)
    (hacc : gamma < a.satFrac) :
    gamma - eta <
      (sumcheckCoefficientCurveGlobalSystem_sourceAssignment H kappa
        nodes hd hsourceWindow hwindow S Y activeNode Gamma hnewWindow a).satFrac := by
  let shared := a.active (Sum.inl ())
  let old := fun e : sumcheckCoefficientEquationIndex (F := F) n OldEq =>
    a.active (Sum.inr (Sum.inl e))
  let new := fun e : sumcheckCoefficientEquationIndex (F := F) n OldEq =>
    a.active (Sum.inr (Sum.inr e))
  let Sat : sumcheckCoefficientEquationIndex (F := F) n OldEq → F → Prop :=
    fun e x =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode e)
        (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
          shared (a.core e.1.1))
        (old e) (Gamma e) (new e) x
  have hacc' : gamma < Probability.eventProb
      (fun p : sumcheckCoefficientEquationIndex (F := F) n OldEq × F =>
        Sat p.1 p.2) := by
    change gamma < Probability.eventProb (fun p :
        sumcheckCoefficientEquationIndex (F := F) n OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (sumcheckCoefficientPolynomial H (kappa p.1.1.1) p.1.1.2 p.1.2
          (a.active (Sum.inl ())) (a.core p.1.1.1))
        (a.active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
        (a.active (Sum.inr (Sum.inr p.1))) p.2)
    have hacc0 := hacc
    rw [sumcheckCoefficientCurveGlobalSystem_satFrac_eq_eventProb
      H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow a] at hacc0
    exact hacc0
  have hpotential : gamma - eta < Probability.eventProb
      (fun e : sumcheckCoefficientEquationIndex (F := F) n OldEq =>
        eta < Probability.eventProb (fun x : F => Sat e x)) :=
    claim34_potential_fraction_gt_of_global_acceptance Sat heta.le hacc'
  have hsource : ∀ e : sumcheckCoefficientEquationIndex (F := F) n OldEq,
      eta < Probability.eventProb (fun x : F => Sat e x) →
        MvPolynomial.eval (fun j => (old e).eval
          (sumcheckCoefficientActivePoint H nodes hd e.1.2 j))
          (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
            shared (a.core e.1.1)) = 0 := by
    intro e he
    have hconj : eta ≤ Probability.eventProb (fun x : F =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode e)
          (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
            shared (a.core e.1.1))
          (old e) (Gamma e) (new e) x) := by
      simpa [Sat] using (le_of_lt he)
    exact curveExtension_restriction (S := S) (d := (n + 1) + 1)
      (r := r) (D := D) (k := k) (rNew := rNew) (R := R) (m :=
        Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H))
      (curveExtensionFieldEmbedding Y) (old e) (Gamma e) (hGamma e)
      (activeNode e) (fun j i => sumcheckCoefficientActivePoint H nodes hd e.1.2 j i)
      (hGammaNode e) (sumcheckCoefficientPolynomial H (kappa e.1.1)
        e.1.2 e.2 shared (a.core e.1.1)) (new e) hinterpolation hcomposition heta
      hthreshold hconj
  have hsourceEvent : Probability.eventProb (fun e :
      sumcheckCoefficientEquationIndex (F := F) n OldEq =>
        eta < Probability.eventProb (fun x : F => Sat e x)) ≤
      Probability.eventProb (fun e : sumcheckCoefficientEquationIndex (F := F) n OldEq =>
        MvPolynomial.eval (fun j => (old e).eval
          (sumcheckCoefficientActivePoint H nodes hd e.1.2 j))
          (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
            shared (a.core e.1.1)) = 0) := by
    apply Probability.eventProb_mono
    intro e he
    exact hsource e he
  have hfinal : gamma - eta < Probability.eventProb (fun e :
      sumcheckCoefficientEquationIndex (F := F) n OldEq =>
        MvPolynomial.eval (fun j => (old e).eval
          (sumcheckCoefficientActivePoint H nodes hd e.1.2 j))
          (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
            shared (a.core e.1.1)) = 0) :=
    lt_of_lt_of_le hpotential hsourceEvent
  have hsourceSat :
      (sumcheckCoefficientCurveGlobalSystem_sourceAssignment H kappa nodes hd
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow a).satFrac =
      Probability.eventProb (fun e : sumcheckCoefficientEquationIndex (F := F) n OldEq =>
        MvPolynomial.eval (fun j =>
          (a.active (Sum.inr (Sum.inl e))).eval
            (sumcheckCoefficientActivePoint H nodes hd e.1.2 j))
          (sumcheckCoefficientPolynomial H (kappa e.1.1) e.1.2 e.2
            (a.active (Sum.inl ())) (a.core e.1.1)) = 0) := by
    unfold RestrictedEqSystem.Assignment.satFrac
    have hcardEq : Fintype.card
          (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
            hsourceWindow hwindow).EqIdx =
        Fintype.card (sumcheckCoefficientEquationIndex (F := F) n OldEq) := by
      change Fintype.card (sumcheckCoefficientEquationIndex (F := F) n OldEq) =
        Fintype.card (sumcheckCoefficientEquationIndex (F := F) n OldEq)
      rfl
    have hne : Fintype.card
          (sumcheckCoefficientCurveSourceSystem H kappa nodes hd
            hsourceWindow hwindow).EqIdx ≠ 0 := Fintype.card_ne_zero
    rw [dite_eq_right hne]
    rw [DHK.eventProb_eq_card_filter_div]
    rw [hcardEq]
    congr 1
  rw [hsourceSat]
  exact hfinal

/-! ### Full-coefficient replacement -/

/-- The full-coefficient system obtained from the two-residual curve
conjunction.  Its active and core data are unchanged; only the equation index
is enlarged by the coefficient vector. -/
noncomputable abbrev sumcheckCoefficientCurveFullCoeffSystem
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew) : RestrictedEqSystem F :=
  RestrictedConjunctionSystem.fullCoeffSystem
    (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow)

/-- A full-coefficient active assignment, viewed as an active assignment of the underlying
conjunction system.  The transport is explicit because the active-domain family of
`fullCoeffSystem` does not unfold at every use site. -/
def sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    ∀ i : (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ActIdx,
      LDF F
        ((sumcheckCoefficientCurveConjunctionSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).activeDomain i).dim
        ((sumcheckCoefficientCurveConjunctionSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).activeDomain i).upperDeg := by
  simpa only [sumcheckCoefficientCurveFullCoeffSystem,
    RestrictedConjunctionSystem.fullCoeffSystem,
    sumcheckCoefficientCurveConjunctionSystem,
    sumcheckCoefficientCurveGlobalSystem,
    sharedCurveExtensionGlobalSystem, sumcheckDomain,
    curveExtensionDomain] using a.active

/-- Forget the coefficient equation index and view a full-coefficient
assignment as an assignment of the underlying curve conjunction target. -/
def sumcheckCoefficientCurveFullCoeffSystem_toGlobalAssignment
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
  (a : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment :=
  { active := by
      simpa only [sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive,
        sumcheckCoefficientCurveFullCoeffSystem,
        RestrictedConjunctionSystem.fullCoeffSystem,
        sumcheckCoefficientCurveConjunctionSystem,
        sumcheckCoefficientCurveGlobalSystem,
        sharedCurveExtensionGlobalSystem, sumcheckDomain,
        curveExtensionDomain] using
        (sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)
    core := a.core }

theorem sumcheckCoefficientCurveFullCoeffSystem_satFrac_eq_global
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).satFrac
      (sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow a) a.core =
      (sumcheckCoefficientCurveFullCoeffSystem_toGlobalAssignment H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow a).satFrac := by
  rw [sumcheckCoefficientCurveGlobalSystem_satFrac_eq_eventProb
    H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow
        (sumcheckCoefficientCurveFullCoeffSystem_toGlobalAssignment H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)]
  unfold RestrictedConjunctionSystem.satFrac
  have hpred :
      (fun p : (sumcheckCoefficientCurveConjunctionSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ConjIdx =>
        ∀ tag,
          (sumcheckCoefficientCurveConjunctionSystem H kappa
            hsourceWindow hwindow S Y activeNode Gamma hnewWindow).evalResidual
            p tag
              (sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)
              a.core = 0) =
      (fun p : (sumcheckCoefficientCurveConjunctionSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).ConjIdx =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode p.1)
          (sumcheckCoefficientPolynomial H (kappa p.1.1.1)
            p.1.1.2 p.1.2
              ((sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
                hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)
                (Sum.inl ()))
              (a.core p.1.1.1))
          ((sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
                hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)
            (Sum.inr (Sum.inl p.1))) (Gamma p.1)
          ((sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
            hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)
            (Sum.inr (Sum.inr p.1))) p.2) := by
    funext p
    have hiff := sumcheckCoefficientCurveConjunctionSystem_fullySat_iff
      H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow
      (sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)
      a.core p
    exact propext hiff
  rw [hpred]
  rfl

/-- The full-coefficient replacement loses at most `1/|F|`: the satisfied fraction of an
assignment of the full-coefficient system is at most that of the induced assignment of the
curve-extension system plus `1/|F|`. -/
theorem sumcheckCoefficientCurveFullCoeffSystem_satFrac_le
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment) :
    a.satFrac ≤
      (sumcheckCoefficientCurveFullCoeffSystem_toGlobalAssignment H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow a).satFrac +
        1 / (Fintype.card F : ℝ) := by
  have h := RestrictedConjunctionSystem.fullCoeffSystem_satFrac_le
    (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow) a
  calc
    a.satFrac ≤
          (sumcheckCoefficientCurveConjunctionSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).satFrac
          (sumcheckCoefficientCurveFullCoeffSystem_toConjunctionActive H kappa
            hsourceWindow hwindow S Y activeNode Gamma hnewWindow a)
          a.core + 1 / (Fintype.card F : ℝ) := by
      exact h
    _ =
        (sumcheckCoefficientCurveFullCoeffSystem_toGlobalAssignment H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow a).satFrac +
          1 / (Fintype.card F : ℝ) := by
      rw [sumcheckCoefficientCurveFullCoeffSystem_satFrac_eq_global
        H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow a]

/-- An assignment satisfying all equations of the curve-extension system gives one satisfying
all equations of the full-coefficient system. -/
theorem sumcheckCoefficientCurveFullCoeffSystem_complete_of_global_satFrac_eq_one
    {n s r k sNew rNew : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (hnewWindow : sNew ≤ rNew)
    (a : (sumcheckCoefficientCurveGlobalSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment)
    (ha : a.satFrac = 1) :
    ∃ a' : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment,
      a'.satFrac = 1 := by
  classical
  obtain ⟨_, hfull⟩ := satFrac_eq_one_elim a ha
  let a' : (sumcheckCoefficientCurveFullCoeffSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow).Assignment :=
    { active := a.active
      core := a.core }
  have hfully :
      (sumcheckCoefficientCurveConjunctionSystem H kappa
        hsourceWindow hwindow S Y activeNode Gamma hnewWindow).fullySat
        a'.active a'.core := by
    intro p tag
    have hp : curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (sumcheckCoefficientPolynomial H (kappa p.1.1.1)
          p.1.1.2 p.1.2 (a.active (Sum.inl ())) (a.core p.1.1.1))
        (a.active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
        (a.active (Sum.inr (Sum.inr p.1))) p.2 :=
      (sumcheckCoefficientCurveGlobalSystem_evalEq_eq_zero_iff
        H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow
        p a).mp (hfull p)
    exact ((sumcheckCoefficientCurveConjunctionSystem_fullySat_iff
      H kappa hsourceWindow hwindow S Y activeNode Gamma hnewWindow
      a'.active a'.core p).mpr (by simpa [a'] using hp)) tag
  have hcoeff := RestrictedConjunctionSystem.fullCoeffSystem_satisfies_of_fullySat
    (sumcheckCoefficientCurveConjunctionSystem H kappa
      hsourceWindow hwindow S Y activeNode Gamma hnewWindow)
    a'.active a'.core hfully
  refine ⟨a', ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card
        (sumcheckCoefficientCurveFullCoeffSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset
        (sumcheckCoefficientCurveFullCoeffSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).EqIdx).filter
      (fun e =>
        (sumcheckCoefficientCurveFullCoeffSystem H kappa
          hsourceWindow hwindow S Y activeNode Gamma hnewWindow).evalEq e
          a'.active a'.core = 0)) = Finset.univ := by
    apply Finset.filter_true_of_mem
    intro e _
    exact hcoeff e
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast hne)]

end CoefficientCurve

end
end
end PCP.DFKRS
