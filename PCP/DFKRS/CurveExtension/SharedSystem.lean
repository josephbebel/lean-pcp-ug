import PCP.DFKRS.CurveExtension.Lemma58
import PCP.DFKRS.MainReduction

/-!
# DFKRS §5.8: curve extension with a shared old active assignment

In the system-representation algorithm of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), the old
active domains stay available while one new curve domain is added for each old equation.  After
arithmetization an equation may use a shared old low-degree function (`LDF`), an
equation-specific sum-check LDF, and its new curve LDF.  The system of
`PCP.DFKRS.CurveExtension.GlobalSystem` (`curveExtensionGlobalSystem`) has a single old LDF,
so it would either identify the equation-specific LDFs or drop the shared one.

This file gives the system with three kinds of active components.  Its per-equation
polynomial may depend on the shared active assignment and the core
assignment, while the curve substitution is performed only on the
equation-specific old LDF.  The main results are completeness,
`sharedCurveExtensionGlobalSystem_complete`, and soundness,
`sharedCurveExtensionGlobalSystem_restriction`, proved from curve interpolation and the
Schwartz–Zippel bound.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section SharedGlobal

variable {OldEq CoreIdx : Type} [Fintype OldEq] [Nonempty OldEq]

/-! ### Source and target systems -/

/-- The old system for the shared-active curve extension.  The shared old LDF is
one active component, and every old equation has its own active
LDF.  The polynomial in the equation-specific values may also depend on the
shared LDF and the core assignment, as the equations do after arithmetization. -/
def sharedCurveExtensionSourceSystem (sharedDomain oldDomain : Domain F)
    {m : ℕ}
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F)) :
    RestrictedEqSystem F where
  ActIdx := Unit ⊕ OldEq
  activeDomain := fun i =>
    match i with
    | Sum.inl _ => sharedDomain
    | Sum.inr _ => oldDomain
  CoreIdx := CoreIdx
  EqIdx := OldEq
  evalEq := fun e active core =>
    MvPolynomial.eval
      (fun j => (active (Sum.inr e)).eval (activePoint e j))
      (psi e (active (Sum.inl ())) core)
  activeDep := fun _ => 2
  coreDep := fun _ => 1

/-- The new system of the shared-active curve extension.  The shared old LDF and the
equation-specific old LDFs are kept, and a third family of active components carries
one curve-extension LDF for each old equation.  Its equations are indexed by an old equation
and a field point `x`, and the equation `(e, x)` is satisfied exactly when the curve-extension
conjunction of `e` holds at `x`. -/
noncomputable def sharedCurveExtensionGlobalSystem
    (sharedDomain oldDomain : Domain F) {m k sNew rNew : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hwindow : sNew ≤ rNew) :
    RestrictedEqSystem F := by
  classical
  exact
    { ActIdx := Unit ⊕ (OldEq ⊕ OldEq)
      activeDomain := fun i =>
        match i with
        | Sum.inl _ => sharedDomain
        | Sum.inr (Sum.inl _) => oldDomain
        | Sum.inr (Sum.inr _) => curveExtensionDomain k sNew rNew hwindow
      CoreIdx := CoreIdx
      EqIdx := OldEq × F
      evalEq := fun p active core =>
        if curveExtensionConjunctionSatisfied
            (curveExtensionFieldEmbedding Y) (activeNode p.1)
            (psi p.1 (active (Sum.inl ())) core)
            (active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
            (active (Sum.inr (Sum.inr p.1))) p.2 then
          0
        else
          1
      activeDep := fun _ => 3
      coreDep := fun _ => 1 }

instance sharedCurveExtensionSourceSystem_eqIdxFintype
    (sharedDomain oldDomain : Domain F) {m : ℕ}
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F)) :
    Fintype (sharedCurveExtensionSourceSystem sharedDomain oldDomain
      psi activePoint).EqIdx := by
  dsimp [sharedCurveExtensionSourceSystem]
  infer_instance

instance sharedCurveExtensionSourceSystem_eqIdxNonempty
    (sharedDomain oldDomain : Domain F) {m : ℕ}
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F)) :
    Nonempty (sharedCurveExtensionSourceSystem sharedDomain oldDomain
      psi activePoint).EqIdx := by
  dsimp [sharedCurveExtensionSourceSystem]
  infer_instance

instance sharedCurveExtensionGlobalSystem_eqIdxFintype
    (sharedDomain oldDomain : Domain F) {m k sNew rNew : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hwindow : sNew ≤ rNew) :
    Fintype (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).EqIdx := by
  dsimp [sharedCurveExtensionGlobalSystem]
  infer_instance

instance sharedCurveExtensionGlobalSystem_eqIdxNonempty
    (sharedDomain oldDomain : Domain F) {m k sNew rNew : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hwindow : sNew ≤ rNew) :
    Nonempty (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).EqIdx := by
  dsimp [sharedCurveExtensionGlobalSystem]
  infer_instance

omit [Fintype F] [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sharedCurveExtensionSourceSystem_evalEq_eq_zero_iff
    (sharedDomain oldDomain : Domain F) {m : ℕ}
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F))
    (e : OldEq)
    (a : (sharedCurveExtensionSourceSystem sharedDomain oldDomain
      psi activePoint).Assignment) :
    (sharedCurveExtensionSourceSystem sharedDomain oldDomain
      psi activePoint).evalEq e a.active a.core = 0 ↔
      MvPolynomial.eval
        (fun j => (a.active (Sum.inr e)).eval (activePoint e j))
        (psi e (a.active (Sum.inl ())) a.core) = 0 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sharedCurveExtensionGlobalSystem_evalEq_eq_zero_iff
    (sharedDomain oldDomain : Domain F) {m k sNew rNew : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hwindow : sNew ≤ rNew) (p : OldEq × F)
    (a : (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).Assignment) :
    (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).evalEq p a.active a.core = 0 ↔
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (psi p.1 (a.active (Sum.inl ())) a.core)
        (a.active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
        (a.active (Sum.inr (Sum.inr p.1))) p.2 := by
  classical
  change (if curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode p.1)
      (psi p.1 (a.active (Sum.inl ())) a.core)
      (a.active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
      (a.active (Sum.inr (Sum.inr p.1))) p.2 then
      (0 : F) else 1) = 0 ↔ _
  by_cases hp : curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode p.1)
      (psi p.1 (a.active (Sum.inl ())) a.core)
      (a.active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
      (a.active (Sum.inr (Sum.inr p.1))) p.2
  · simp [hp]
  · simp [hp]

/-! ### Satisfaction fractions as event probabilities -/

omit [Fintype F] in
theorem sharedCurveExtensionSourceSystem_satFrac_eq_eventProb
    (sharedDomain oldDomain : Domain F) {m : ℕ}
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F))
    (a : (sharedCurveExtensionSourceSystem sharedDomain oldDomain
      psi activePoint).Assignment) :
    a.satFrac = Probability.eventProb (fun e : OldEq =>
      MvPolynomial.eval
        (fun j => (a.active (Sum.inr e)).eval (activePoint e j))
        (psi e (a.active (Sum.inl ())) a.core) = 0) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (sharedCurveExtensionSourceSystem sharedDomain oldDomain
        psi activePoint).EqIdx = Fintype.card OldEq := rfl
  have hne : Fintype.card
      (sharedCurveExtensionSourceSystem sharedDomain oldDomain
        psi activePoint).EqIdx ≠ 0 := Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1

theorem sharedCurveExtensionGlobalSystem_satFrac_eq_eventProb
    (sharedDomain oldDomain : Domain F) {m k sNew rNew : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hwindow : sNew ≤ rNew)
    (a : (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).Assignment) :
    a.satFrac = Probability.eventProb (fun p : OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (psi p.1 (a.active (Sum.inl ())) a.core)
        (a.active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
        (a.active (Sum.inr (Sum.inr p.1))) p.2) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
        psi activeNode Gamma hwindow).EqIdx =
      Fintype.card (OldEq × F) := rfl
  have hne : Fintype.card
      (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
        psi activeNode Gamma hwindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  exact sharedCurveExtensionGlobalSystem_evalEq_eq_zero_iff
    sharedDomain oldDomain S H Y psi activeNode Gamma hwindow p a

/-- The satisfied fraction of the new system is the average over old equations `e` of the
fraction of field points at which the conjunction of `e` holds. -/
theorem sharedCurveExtensionGlobalSystem_satFrac_eq_fiberAvg
    (sharedDomain oldDomain : Domain F) {m k sNew rNew : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hwindow : sNew ≤ rNew)
    (a : (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).Assignment) :
    a.satFrac = Probability.avg (fun e : OldEq =>
      Probability.eventProb (fun x : F =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode e)
          (psi e (a.active (Sum.inl ())) a.core)
          (a.active (Sum.inr (Sum.inl e))) (Gamma e)
          (a.active (Sum.inr (Sum.inr e))) x)) := by
  rw [sharedCurveExtensionGlobalSystem_satFrac_eq_eventProb
    sharedDomain oldDomain S H Y psi activeNode Gamma hwindow a]
  rw [Probability.eventProb_prod_eq_avg_right]

/-- Forget the newly added curve LDFs and retain the shared old LDF, the
equation-specific old LDFs, and the core assignment. -/
def sharedCurveExtensionGlobalSystem_sourceAssignment
    (sharedDomain oldDomain : Domain F) {m k sNew rNew : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F))
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hwindow : sNew ≤ rNew)
    (a : (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).Assignment) :
    (sharedCurveExtensionSourceSystem sharedDomain oldDomain
      psi activePoint).Assignment :=
  { active := fun i =>
      match i with
      | Sum.inl _ => a.active (Sum.inl ())
      | Sum.inr e => a.active (Sum.inr (Sum.inl e))
    core := a.core }

/-! ### Extension -/

/-- **Completeness.**  If `S` is nonempty, the curves have degree `≤ D` with
`oldDomain.upperDeg * D ≤ |S| - 1`, pass through the active points at the active nodes, and the
old LDFs `old e` satisfy every old equation together with `shared` and `core`, then the new
system has an assignment satisfying all equations. -/
theorem sharedCurveExtensionGlobalSystem_complete
    (sharedDomain oldDomain : Domain F) {m k sNew rNew D : ℕ}
    (S : Finset F) (hS : S.Nonempty) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F))
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (shared : LDF F sharedDomain.dim sharedDomain.upperDeg)
    (old : OldEq → LDF F oldDomain.dim oldDomain.upperDeg)
    (core : CoreIdx → F)
    (hGamma : ∀ (e : OldEq) (i : Fin oldDomain.dim),
      (Gamma e i).totalDegree ≤ D)
    (hdegree : oldDomain.upperDeg * D ≤ S.card - 1)
    (hGammaNode : ∀ (e : OldEq) (j : Fin m) (i : Fin oldDomain.dim),
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode e j : F))
        (Gamma e i) = activePoint e j i)
    (hsource : ∀ e : OldEq,
      MvPolynomial.eval
        (fun j => (old e).eval (activePoint e j))
        (psi e shared core) = 0)
    (hwindow : sNew ≤ rNew) (hgrid : k * (H.card - 1) ≤ sNew) :
    ∃ a : (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).Assignment, a.satFrac = 1 := by
  classical
  let new : OldEq → LDF F k rNew := fun e =>
    (curveExtensionLDF H Y (old e) (Gamma e)).ofLE (hgrid.trans hwindow)
  let a : (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).Assignment :=
    { active := fun i =>
        match i with
        | Sum.inl _ => shared
        | Sum.inr (Sum.inl e) => old e
        | Sum.inr (Sum.inr e) => new e
      core := core }
  refine ⟨a, ?_⟩
  rw [sharedCurveExtensionGlobalSystem_satFrac_eq_eventProb
    sharedDomain oldDomain S H Y psi activeNode Gamma hwindow a]
  have hall : ∀ p : OldEq × F,
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (psi p.1 shared core) (old p.1) (Gamma p.1) (new p.1) p.2 := by
    rintro ⟨e, x⟩
    have h := curveExtension_extension (S := S) (d := oldDomain.dim)
      (r := oldDomain.upperDeg) (D := D) (k := k) (sNew := sNew)
      (rNew := rNew) hS H Y (old e) (Gamma e) (hGamma e) hdegree
      (activeNode e) (activePoint e) (hGammaNode e) (psi e shared core)
      (hsource e) hwindow hgrid x
    exact h
  have hevent : (fun p : OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (psi p.1 shared core) (old p.1) (Gamma p.1) (new p.1) p.2) =
      (fun _ => True) := by
    funext p
    exact propext ⟨fun _ => True.intro, fun _ => hall p⟩
  change Probability.eventProb (fun p : OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (psi p.1 shared core) (old p.1) (Gamma p.1) (new p.1) p.2) = 1
  rw [hevent]
  have hindicator : Probability.propIndicator (True : Prop) = (1 : ℝ) := by
    simp [Probability.propIndicator]
  exact (Probability.eventProb_const (Ω := OldEq × F) True).trans hindicator

/-! ### Restriction -/

/-- **Soundness.**  If `R/|F| < η`, where `R` bounds `|S| - 1` and the degree
`oldDomain.upperDeg * D` of the curve restrictions, and an assignment of the new system
satisfies more than a `γ` fraction of its equations, then the retained old assignment
(`sharedCurveExtensionGlobalSystem_sourceAssignment`) satisfies more than a `γ - η` fraction
of the old equations. -/
theorem sharedCurveExtensionGlobalSystem_restriction
    (sharedDomain oldDomain : Domain F) {m k sNew rNew D R : ℕ}
    (S : Finset F) (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq →
      LDF F sharedDomain.dim sharedDomain.upperDeg →
      (CoreIdx → F) → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (activePoint : OldEq → Fin m → (Fin oldDomain.dim → F))
    (Gamma : OldEq → Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hGamma : ∀ (e : OldEq) (i : Fin oldDomain.dim),
      (Gamma e i).totalDegree ≤ D)
    (hGammaNode : ∀ (e : OldEq) (j : Fin m) (i : Fin oldDomain.dim),
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode e j : F))
        (Gamma e i) = activePoint e j i)
    (hinterpolation : S.card - 1 ≤ R)
    (hcomposition : oldDomain.upperDeg * D ≤ R)
    (hwindow : sNew ≤ rNew) {eta gamma : ℝ} (heta : 0 < eta)
    (hthreshold : (R : ℝ) / (Fintype.card F : ℝ) < eta)
    (a : (sharedCurveExtensionGlobalSystem sharedDomain oldDomain S H Y
      psi activeNode Gamma hwindow).Assignment)
    (hacc : gamma < a.satFrac) :
    gamma - eta <
      (sharedCurveExtensionGlobalSystem_sourceAssignment sharedDomain oldDomain
        S H Y psi activeNode activePoint Gamma hwindow a).satFrac := by
  let shared : LDF F sharedDomain.dim sharedDomain.upperDeg := a.active (Sum.inl ())
  let old : OldEq → LDF F oldDomain.dim oldDomain.upperDeg := fun e =>
    a.active (Sum.inr (Sum.inl e))
  let new : OldEq → LDF F k rNew := fun e =>
    a.active (Sum.inr (Sum.inr e))
  let Sat : OldEq → F → Prop := fun e x =>
    curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode e)
      (psi e shared a.core) (old e) (Gamma e) (new e) x
  have hacc' : gamma < Probability.eventProb (fun p : OldEq × F => Sat p.1 p.2) := by
    change gamma < Probability.eventProb (fun p : OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1)
        (psi p.1 (a.active (Sum.inl ())) a.core)
        (a.active (Sum.inr (Sum.inl p.1))) (Gamma p.1)
        (a.active (Sum.inr (Sum.inr p.1))) p.2)
    have hacc0 := hacc
    rw [sharedCurveExtensionGlobalSystem_satFrac_eq_eventProb
      sharedDomain oldDomain S H Y psi activeNode Gamma hwindow a] at hacc0
    exact hacc0
  have hpotential : gamma - eta < Probability.eventProb
      (fun e : OldEq => eta < Probability.eventProb (fun x : F => Sat e x)) :=
    claim34_potential_fraction_gt_of_global_acceptance Sat heta.le hacc'
  have hsource : ∀ e : OldEq,
      eta < Probability.eventProb (fun x : F => Sat e x) →
        MvPolynomial.eval (fun j => (old e).eval (activePoint e j))
          (psi e shared a.core) = 0 := by
    intro e he
    have hconj : eta ≤ Probability.eventProb (fun x : F =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode e)
          (psi e shared a.core) (old e) (Gamma e) (new e) x) := by
      simpa [Sat] using (le_of_lt he)
    exact curveExtension_restriction (S := S) (d := oldDomain.dim)
      (r := oldDomain.upperDeg) (D := D) (k := k) (rNew := rNew) (R := R)
      (m := m) (curveExtensionFieldEmbedding Y) (old e) (Gamma e)
      (hGamma e) (activeNode e) (activePoint e) (hGammaNode e)
      (psi e shared a.core) (new e) hinterpolation hcomposition heta
      hthreshold hconj
  have hsourceEvent : Probability.eventProb (fun e : OldEq =>
      eta < Probability.eventProb (fun x : F => Sat e x)) ≤ Probability.eventProb (fun e : OldEq =>
        MvPolynomial.eval (fun j => (old e).eval (activePoint e j))
          (psi e shared a.core) = 0) := by
    apply Probability.eventProb_mono
    intro e he
    exact hsource e he
  have hfinal : gamma - eta < Probability.eventProb (fun e : OldEq =>
      MvPolynomial.eval (fun j => (old e).eval (activePoint e j))
        (psi e shared a.core) = 0) :=
    lt_of_lt_of_le hpotential hsourceEvent
  rw [sharedCurveExtensionSourceSystem_satFrac_eq_eventProb
    sharedDomain oldDomain psi activePoint
    (sharedCurveExtensionGlobalSystem_sourceAssignment sharedDomain oldDomain
      S H Y psi activeNode activePoint Gamma hwindow a)]
  exact hfinal

end SharedGlobal

end
end
end PCP.DFKRS
