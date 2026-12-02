import PCP.DFKRS.Linearization.CoefficientPackaging
import PCP.DFKRS.SystemRepresentation

/-!
# DFKRS §5.9: the multi-active linearization system

In the sum-check coefficient family of Section 5 of Dinur–Fischer–Kindler–Raz–Safra, each base
equation has its own active low-degree function (LDF), and the equations also carry
equation-dependent coefficients and read a shared core assignment. The one-active system
`linearizationGlobalSystem` does not model this: it would replace the family by a single old LDF,
identifying distinct active domains.

This file defines source and target systems with many active slots. Each equation selects its
active slot with `actOf`; the target keeps the old and new LDFs in separate tagged active slots
(`Sum.inl` and `Sum.inr`) and reuses the original core assignment. The completeness and
restriction theorems apply the three-equation linearization of a single equation to each fiber
of the equation index, and the last part specializes everything to the sum-check coefficient
family.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section MultiActive

variable {D : ℕ} {Act Eq CoreIdx : Type}
variable [Fintype Eq] [Fintype CoreIdx]

/-! ### The source and target systems -/

/-- The old multi-active system whose equations are the linearized active
expressions.  An equation selects its old active slot with `actOf`; the core
expression remains a function of the complete shared core assignment. -/
def multiLinearizationSourceSystem
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F) :
    RestrictedEqSystem F :=
  { ActIdx := Act
    activeDomain := oldDomain
    CoreIdx := CoreIdx
    EqIdx := Eq
    evalEq := fun e active core =>
      (∑ i : Fin D, alpha e i *
        (active (actOf e)).eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 =>
            ((Finset.equivFin S).symm (Fin.castLE hD i) : F))
          (Gamma (actOf e) j))) -
        coreValue e core
    activeDep := fun _ => 1
    coreDep := fun _ => Fintype.card CoreIdx }

/-- The global target system for the multi-active uniformization family.  The
left tagged slot is the old LDF for each active index and the right tagged
slot is its new degree-window LDF.  Generated equations retain their source
equation index and select the corresponding active pair with `actOf`. -/
noncomputable def multiLinearizationGlobalSystem
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    RestrictedEqSystem F := by
  classical
  exact
    { ActIdx := Sum Act Act
      activeDomain := fun i =>
        match i with
        | Sum.inl a => oldDomain a
        | Sum.inr _ => linearizationRepresentationDomain S rNew hwindow
      CoreIdx := CoreIdx
      EqIdx := Eq × linearizationConjunctionIndex S
      evalEq := fun p active core =>
        if linearizationUniformConjunctionSatisfied S hD (alpha p.1)
            (coreValue p.1 core) (active (Sum.inr (actOf p.1)))
            (active (Sum.inl (actOf p.1))) (Gamma (actOf p.1)) p.2 then
          0
        else
          1
      activeDep := fun _ => 2
      coreDep := fun _ => Fintype.card CoreIdx }

instance multiLinearizationSourceSystem_eqIdxFintype
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F) :
    Fintype (multiLinearizationSourceSystem S hD actOf alpha coreValue
      oldDomain Gamma).EqIdx := by
  dsimp [multiLinearizationSourceSystem]
  infer_instance

instance multiLinearizationSourceSystem_eqIdxNonempty [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F) :
    Nonempty (multiLinearizationSourceSystem S hD actOf alpha coreValue
      oldDomain Gamma).EqIdx := by
  dsimp [multiLinearizationSourceSystem]
  infer_instance

instance multiLinearizationGlobalSystem_eqIdxFintype
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    Fintype (multiLinearizationGlobalSystem S hD actOf alpha coreValue
      oldDomain Gamma hwindow).EqIdx := by
  dsimp [multiLinearizationGlobalSystem]
  infer_instance

instance multiLinearizationGlobalSystem_eqIdxNonempty [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    Nonempty (multiLinearizationGlobalSystem S hD actOf alpha coreValue
      oldDomain Gamma hwindow).EqIdx := by
  dsimp [multiLinearizationGlobalSystem]
  infer_instance

omit [Fintype F] [Fintype Eq] in
@[simp] theorem multiLinearizationSourceSystem_activeDep
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    (e : Eq) :
    (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain Gamma).activeDep e = 1 := by
  rfl

omit [Fintype F] [Fintype Eq] in
@[simp] theorem multiLinearizationSourceSystem_coreDep
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    (e : Eq) :
    (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain Gamma).coreDep e =
      Fintype.card CoreIdx := by
  rfl

omit [Fintype Eq] in
@[simp] theorem multiLinearizationGlobalSystem_activeDep
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) (e) :
    (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).activeDep e = 2 := by
  rfl

omit [Fintype Eq] in
@[simp] theorem multiLinearizationGlobalSystem_coreDep
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) (e) :
    (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).coreDep e = Fintype.card CoreIdx := by
  rfl

/-! ### Exact evaluator identities -/

omit [Fintype F] [Fintype Eq] in
@[simp] theorem multiLinearizationSourceSystem_evalEq_eq_zero_iff
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    (e : Eq)
    (a : (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain Gamma).Assignment) :
    (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain Gamma).evalEq
        e a.active a.core = 0 ↔
      (∑ i : Fin D, alpha e i *
        (a.active (actOf e)).eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 =>
            ((Finset.equivFin S).symm (Fin.castLE hD i) : F))
          (Gamma (actOf e) j))) = coreValue e a.core := by
  change (_ - coreValue e a.core = 0) ↔ _
  exact sub_eq_zero

omit [Fintype Eq] in
@[simp] theorem multiLinearizationGlobalSystem_evalEq_eq_zero_iff
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (p : Eq × linearizationConjunctionIndex S)
    (a : (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).Assignment) :
    (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).evalEq p a.active a.core = 0 ↔
      linearizationUniformConjunctionSatisfied S hD (alpha p.1)
        (coreValue p.1 a.core) (a.active (Sum.inr (actOf p.1)))
        (a.active (Sum.inl (actOf p.1))) (Gamma (actOf p.1)) p.2 := by
  classical
  change (if linearizationUniformConjunctionSatisfied S hD (alpha p.1)
      (coreValue p.1 a.core) (a.active (Sum.inr (actOf p.1)))
      (a.active (Sum.inl (actOf p.1))) (Gamma (actOf p.1)) p.2 then
      (0 : F) else 1) = 0 ↔ _
  by_cases hp : linearizationUniformConjunctionSatisfied S hD (alpha p.1)
      (coreValue p.1 a.core) (a.active (Sum.inr (actOf p.1)))
      (a.active (Sum.inl (actOf p.1))) (Gamma (actOf p.1)) p.2
  · simp [hp]
  · simp [hp]

/-! ### Packaging the three equations for coefficient extraction -/

/-- The three tagged linearization equations at one generated
`(e,x,y,t)` index.  These are the field-valued residuals from the
paper, rather than indicators of their propositions; this is the expression
used by Proposition 3.7's coefficient replacement. -/
noncomputable def multiLinearizationConjunctionSystem
    [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    RestrictedConjunctionSystem (F := F) := by
  classical
  exact
    { ActIdx := Sum Act Act
      activeDomain :=
        (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
          Gamma hwindow).activeDomain
      CoreIdx := CoreIdx
      ConjIdx := Eq × linearizationConjunctionIndex S
      ResidualIdx := linearizationEquationIndex
      evalResidual := fun p tag active core =>
        if tag = 0 then
          (active (Sum.inr (actOf p.1))).eval
              (linearizationActivePoint S hD (alpha p.1)) -
            coreValue p.1 core
        else if tag = 1 then
          (active (Sum.inr (actOf p.1))).eval
              (linearizationBasisPoint S p.2.1) -
            (active (Sum.inl (actOf p.1))).eval
              (fun j => MvPolynomial.eval
                (fun _ : Fin 1 => p.2.1) (Gamma (actOf p.1) j))
        else
          (active (Sum.inr (actOf p.1))).eval
              (fun j => p.2.2.2 * p.2.2.1 j) -
            p.2.2.2 * (active (Sum.inr (actOf p.1))).eval p.2.2.1
      activeDep := fun _ _ => 2
      coreDep := fun _ _ => Fintype.card CoreIdx }

/-- Pointwise, all three tagged conjunction residuals vanish exactly when the
corresponding global target equation is satisfied. -/
theorem multiLinearizationConjunctionSystem_evalResidual_zero_iff
    [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (active : ∀ i : Sum Act Act,
      LDF F
        ((multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
          Gamma hwindow).activeDomain i).dim
        ((multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
          Gamma hwindow).activeDomain i).upperDeg)
    (core : CoreIdx → F)
    (p : Eq × linearizationConjunctionIndex S) :
      (∀ tag : linearizationEquationIndex,
      (multiLinearizationConjunctionSystem S hD actOf alpha coreValue oldDomain
        Gamma hwindow).evalResidual p tag active core = 0) ↔
      (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
        Gamma hwindow).evalEq p active core = 0 := by
  classical
  rw [multiLinearizationGlobalSystem_evalEq_eq_zero_iff
    S hD actOf alpha coreValue oldDomain Gamma hwindow p
    { active := active, core := core }]
  have htag (tag : linearizationEquationIndex) :
      (multiLinearizationConjunctionSystem S hD actOf alpha coreValue oldDomain
        Gamma hwindow).evalResidual p tag active core = 0 ↔
      linearizationEquationSatisfied S hD (alpha p.1) (coreValue p.1 core)
        (active (Sum.inr (actOf p.1)))
        (active (Sum.inl (actOf p.1)))
        (Gamma (actOf p.1)) tag p.2.1 p.2.2.1 p.2.2.2 := by
    fin_cases tag
    · simp [multiLinearizationConjunctionSystem,
        linearizationEquationSatisfied, sub_eq_zero]
      rfl
    · simp [multiLinearizationConjunctionSystem,
        linearizationEquationSatisfied, sub_eq_zero]
      rfl
    · simp [multiLinearizationConjunctionSystem,
        linearizationEquationSatisfied, linearizationVerifierEvent,
        sub_eq_zero]
      rfl
  constructor
  · intro h
    apply (linearizationUniformConjunction_iff_tagged
      S hD (alpha p.1) (coreValue p.1 core)
      (active (Sum.inr (actOf p.1))) (active (Sum.inl (actOf p.1)))
      (Gamma (actOf p.1)) p.2).mpr
    intro tag
    exact (htag tag).mp (h tag)
  · intro h tag
    have hu := (linearizationUniformConjunction_iff_tagged
      S hD (alpha p.1) (coreValue p.1 core)
      (active (Sum.inr (actOf p.1))) (active (Sum.inl (actOf p.1)))
      (Gamma (actOf p.1)) p.2).mp h tag
    exact (htag tag).mpr hu

/-- The conjunction's fully-satisfied event is the global target system's
all-equations-satisfied event. -/
theorem multiLinearizationConjunctionSystem_fullySat_iff_global
    [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (active : ∀ i : Sum Act Act,
      LDF F
        ((multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
          Gamma hwindow).activeDomain i).dim
        ((multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
          Gamma hwindow).activeDomain i).upperDeg)
    (core : CoreIdx → F) :
    (multiLinearizationConjunctionSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).fullySat active core ↔
      ∀ p : Eq × linearizationConjunctionIndex S,
        (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
          Gamma hwindow).evalEq p active core = 0 := by
  constructor
  · intro h p
    exact (multiLinearizationConjunctionSystem_evalResidual_zero_iff
      S hD actOf alpha coreValue oldDomain Gamma hwindow active core p).mp
      (fun tag => h p tag)
  · intro h p tag
    exact (multiLinearizationConjunctionSystem_evalResidual_zero_iff
      S hD actOf alpha coreValue oldDomain Gamma hwindow active core p).mpr
      (h p) tag

/-! ### Satisfaction fractions as event probabilities -/

omit [Fintype F] in
theorem multiLinearizationSourceSystem_satFrac_eq_eventProb
    [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    (a : (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain
      Gamma).Assignment) :
    a.satFrac = Probability.eventProb
      (fun e : Eq =>
        (∑ i : Fin D, alpha e i *
          (a.active (actOf e)).eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin S).symm (Fin.castLE hD i) : F))
            (Gamma (actOf e) j))) = coreValue e a.core) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain
        Gamma).EqIdx = Fintype.card Eq := rfl
  have hne : Fintype.card
      (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain
        Gamma).EqIdx ≠ 0 := Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr (s := (Finset.univ : Finset Eq))
  intro e _
  exact multiLinearizationSourceSystem_evalEq_eq_zero_iff
    S hD actOf alpha coreValue oldDomain Gamma e a

theorem multiLinearizationGlobalSystem_satFrac_eq_eventProb
    [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (a : (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).Assignment) :
    a.satFrac = Probability.eventProb
      (fun p : Eq × linearizationConjunctionIndex S =>
        linearizationUniformConjunctionSatisfied S hD (alpha p.1)
          (coreValue p.1 a.core) (a.active (Sum.inr (actOf p.1)))
          (a.active (Sum.inl (actOf p.1))) (Gamma (actOf p.1)) p.2) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
        Gamma hwindow).EqIdx = Fintype.card (Eq × linearizationConjunctionIndex S) := rfl
  have hne : Fintype.card
      (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
        Gamma hwindow).EqIdx ≠ 0 := Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
    (s := (Finset.univ : Finset (Eq × linearizationConjunctionIndex S)))
  intro p _
  exact multiLinearizationGlobalSystem_evalEq_eq_zero_iff
    S hD actOf alpha coreValue oldDomain Gamma hwindow p a

/-! ### Exact conjunction/global satisfaction-fraction equality -/

theorem multiLinearizationConjunctionSystem_satFrac_eq_globalSystem_satFrac
    [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (a : (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).Assignment) :
    (multiLinearizationConjunctionSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).satFrac a.active a.core = a.satFrac := by
  rw [multiLinearizationGlobalSystem_satFrac_eq_eventProb
    S hD actOf alpha coreValue oldDomain Gamma hwindow a]
  unfold RestrictedConjunctionSystem.satFrac
  apply congrArg Probability.eventProb
  funext p
  apply propext
  exact (multiLinearizationConjunctionSystem_evalResidual_zero_iff
    S hD actOf alpha coreValue oldDomain Gamma hwindow a.active a.core p).trans
    (multiLinearizationGlobalSystem_evalEq_eq_zero_iff
      S hD actOf alpha coreValue oldDomain Gamma hwindow p a)

/-! ### Forgetting the new active component -/

/-- Restrict a target assignment to the old active slots.  The core
assignment is shared unchanged, so this is the source assignment appearing in
the global restriction theorem. -/
def multiLinearizationGlobalSystem_sourceAssignment
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (a : (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).Assignment) :
    (multiLinearizationSourceSystem S hD actOf alpha coreValue oldDomain
      Gamma).Assignment :=
  { active := fun i => a.active (Sum.inl i)
    core := a.core }

/-! ### Completeness -/

/-- A family of satisfying old equations extends to the linear
encodings in the new active slots.  The same core assignment is retained, and
each equation uses the old/new pair selected by `actOf`. -/
theorem multiLinearizationGlobalSystem_complete
    [Nonempty Eq]
    (S : Finset F) (hS : S.Nonempty) (hD : D ≤ S.card)
    (actOf : Eq → Act) (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    (g : ∀ a, LDF F (oldDomain a).dim (oldDomain a).upperDeg)
    (hGamma : ∀ a i, (Gamma a i).totalDegree ≤ D - 1)
    (hdegree : ∀ a, (oldDomain a).upperDeg * (D - 1) ≤ S.card - 1)
    (core0 : CoreIdx → F)
    (hOld : ∀ e, (∑ i : Fin D, alpha e i *
      (g (actOf e)).eval (fun j => MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin S).symm (Fin.castLE hD i) : F))
        (Gamma (actOf e) j))) = coreValue e core0)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    ∃ a : (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).Assignment, a.satFrac = 1 := by
  classical
  let f : ∀ a, LDF F S.card rNew :=
    fun a => (linearizationEncodingLDF S (g a) (Gamma a)).ofLE hwindow
  let a : (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).Assignment :=
    { active := fun i =>
        match i with
        | Sum.inl act => g act
        | Sum.inr act => f act
      core := core0 }
  refine ⟨a, ?_⟩
  rw [multiLinearizationGlobalSystem_satFrac_eq_eventProb
    S hD actOf alpha coreValue oldDomain Gamma hwindow a]
  have hall : ∀ p : Eq × linearizationConjunctionIndex S,
      linearizationUniformConjunctionSatisfied S hD (alpha p.1)
        (coreValue p.1 core0)
        (a.active (Sum.inr (actOf p.1)))
        (a.active (Sum.inl (actOf p.1)))
        (Gamma (actOf p.1)) p.2 := by
    intro p
    have h := linearizationUniformConjunction_extension_of_sub_one
      S hS hD (alpha p.1) (coreValue p.1 core0)
      (g (actOf p.1)) (Gamma (actOf p.1))
      (hGamma (actOf p.1)) (hdegree (actOf p.1))
      (hOld p.1) p.2
    change
      (f (actOf p.1)).eval
          (linearizationActivePoint S hD (alpha p.1)) =
          coreValue p.1 core0 ∧
        (f (actOf p.1)).eval
            (linearizationBasisPoint S p.2.1) =
          (g (actOf p.1)).eval
            (fun j => MvPolynomial.eval
              (fun _ : Fin 1 => p.2.1) (Gamma (actOf p.1) j)) ∧
        linearizationVerifierEvent (f (actOf p.1))
          (Fin.cons p.2.2.2 p.2.2.1)
    rcases h with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · change (linearizationEncodingLDF S (g (actOf p.1))
          (Gamma (actOf p.1))).eval
          (linearizationActivePoint S hD (alpha p.1)) =
          coreValue p.1 core0
      exact h0
    · change (linearizationEncodingLDF S (g (actOf p.1))
          (Gamma (actOf p.1))).eval
          (linearizationBasisPoint S p.2.1) =
          (g (actOf p.1)).eval
            (fun j => MvPolynomial.eval
              (fun _ : Fin 1 => p.2.1) (Gamma (actOf p.1) j))
      exact h1
    · exact h2
  have hevent :
      (fun p : Eq × linearizationConjunctionIndex S =>
        linearizationUniformConjunctionSatisfied S hD (alpha p.1)
          (coreValue p.1 core0)
          (a.active (Sum.inr (actOf p.1)))
          (a.active (Sum.inl (actOf p.1)))
          (Gamma (actOf p.1)) p.2) =
      (fun _ => True) := by
    funext p
    exact propext ⟨fun _ => True.intro, fun _ => hall p⟩
  rw [hevent]
  have hindicator : Probability.propIndicator (True : Prop) = (1 : ℝ) := by
    simp [Probability.propIndicator]
  exact (Probability.eventProb_const
    (Ω := Eq × linearizationConjunctionIndex S) True).trans hindicator

/-! ### Restriction and the heavy-equation threshold -/

/-- Soundness of the multi-active linearization: if an assignment of the target accepts more than
a `gamma` fraction of its equations, then its restriction to the old active slots satisfies more
than a `gamma - eta` fraction of the source equations. An averaging argument over the full
equation index yields many equations whose fiber accepts with probability above `eta`; the
one-equation restriction theorem `linearizationUniformConjunction_restriction_of_degree` is then
applied to each such equation. -/
theorem multiLinearizationGlobalSystem_restriction
    [Nonempty Eq]
    (S : Finset F) (hD : D ≤ S.card) (actOf : Eq → Act)
    (alpha : Eq → Fin D → F)
    (coreValue : Eq → (CoreIdx → F) → F)
    (oldDomain : Act → Domain F)
    (Gamma : ∀ a, Fin (oldDomain a).dim → MvPolynomial (Fin 1) F)
    {rNew Rlin Rcurve : ℕ}
    (hGamma : ∀ a i, (Gamma a i).totalDegree ≤ D - 1)
    (hscale : 2 * rNew ≤ Rlin) (hscalar : rNew + 1 ≤ Rlin)
    (hleft : S.card - 1 ≤ Rcurve)
    (hright : ∀ a, (oldDomain a).upperDeg * (D - 1) ≤ Rcurve)
    {eta gamma : ℝ} (heta : 0 < eta)
    (hthreshold : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) ≤ eta)
    (hlinerror : (Rlin : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (hcurveerror : (Rcurve : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (hwindow : 1 ≤ rNew)
    (a : (multiLinearizationGlobalSystem S hD actOf alpha coreValue oldDomain
      Gamma hwindow).Assignment)
    (hacc : gamma < a.satFrac) :
    gamma - eta <
      (multiLinearizationGlobalSystem_sourceAssignment S hD actOf alpha
        coreValue oldDomain Gamma hwindow a).satFrac := by
  let Sat : Eq → linearizationConjunctionIndex S → Prop := fun e p =>
    linearizationUniformConjunctionSatisfied S hD (alpha e)
      (coreValue e a.core) (a.active (Sum.inr (actOf e)))
      (a.active (Sum.inl (actOf e))) (Gamma (actOf e)) p
  have hacc' : gamma < Probability.eventProb
      (fun p : Eq × linearizationConjunctionIndex S => Sat p.1 p.2) := by
    rw [← multiLinearizationGlobalSystem_satFrac_eq_eventProb
      S hD actOf alpha coreValue oldDomain Gamma hwindow a]
    exact hacc
  have hpotential : gamma - eta < Probability.eventProb
      (fun e : Eq => eta < Probability.eventProb (fun p => Sat e p)) :=
    claim34_potential_fraction_gt_of_global_acceptance Sat heta.le hacc'
  have hsource : ∀ e : Eq,
      eta < Probability.eventProb (fun p : linearizationConjunctionIndex S => Sat e p) →
        (∑ i : Fin D, alpha e i *
          (a.active (Sum.inl (actOf e))).eval
            (fun j => MvPolynomial.eval
              (fun _ : Fin 1 =>
                ((Finset.equivFin S).symm (Fin.castLE hD i) : F))
              (Gamma (actOf e) j))) = coreValue e a.core := by
    intro e he
    exact linearizationUniformConjunction_restriction_of_degree
      S hD (alpha e) (coreValue e a.core)
      (a.active (Sum.inr (actOf e))) (a.active (Sum.inl (actOf e)))
      (Gamma (actOf e)) (hGamma (actOf e)) hscale hscalar hleft
      (hright (actOf e)) heta hthreshold hlinerror hcurveerror (le_of_lt he)
  have hsourceEvent :
      Probability.eventProb
        (fun e : Eq => eta < Probability.eventProb (fun p => Sat e p)) ≤
      Probability.eventProb (fun e : Eq =>
        (∑ i : Fin D, alpha e i *
          (a.active (Sum.inl (actOf e))).eval
            (fun j => MvPolynomial.eval
              (fun _ : Fin 1 =>
                ((Finset.equivFin S).symm (Fin.castLE hD i) : F))
              (Gamma (actOf e) j))) = coreValue e a.core) := by
    apply Probability.eventProb_mono
    intro e he
    exact hsource e he
  rw [multiLinearizationSourceSystem_satFrac_eq_eventProb
    S hD actOf alpha coreValue oldDomain Gamma
    (multiLinearizationGlobalSystem_sourceAssignment S hD actOf alpha
      coreValue oldDomain Gamma hwindow a)]
  exact lt_of_lt_of_le hpotential hsourceEvent

/-! ### The concrete coefficient-family specialization -/

/-- The equation-indexed coefficient family instantiated in the generic
multi-active source system.  The active selector keeps one new curve LDF per
base equation, while the equation index retains `(e,t,lambda)` and the core
value is the tagged global core linear form. -/
noncomputable def sumcheckCoefficientCurveMultiLinearizationSourceSystem
    {n k : ℕ} {OldEq : Type} [Fintype OldEq]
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
    RestrictedEqSystem F :=
  multiLinearizationSourceSystem
    (D := Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (Act := sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (Eq :=
      (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) × (Fin 2 → F))
    (CoreIdx := SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
    T hD
    (fun p => p.1.1)
    (fun p => sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2 p.1.2 p.2)
    (fun p core =>
      (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
        p.1.2 p.1.1.2 p.2).eval core)
    (fun _ => curveExtensionDomain k 1 rNew hwindow)
    (fun e => sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)

/-- The corresponding concrete coefficient target system: old and new LDFs
are both retained for every base equation, while all `(e,t,lambda)` equation
indices share the original tagged core assignment. -/
noncomputable def sumcheckCoefficientCurveMultiLinearizationGlobalSystem
    {n k : ℕ} {OldEq : Type} [Fintype OldEq]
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
    RestrictedEqSystem F :=
  multiLinearizationGlobalSystem
    (D := Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (Act := sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (Eq :=
      (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) × (Fin 2 → F))
    (CoreIdx := SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
    T hD
    (fun p => p.1.1)
    (fun p => sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2 p.1.2 p.2)
    (fun p core =>
      (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
        p.1.2 p.1.1.2 p.2).eval core)
    (fun _ => curveExtensionDomain k 1 rNew hwindow)
    (fun e => sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)
    hwindow

instance sumcheckCoefficientCurveMultiLinearizationSourceSystem_eqIdxFintype
    {n k : ℕ} {OldEq : Type} [Fintype OldEq]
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
    Fintype (sumcheckCoefficientCurveMultiLinearizationSourceSystem H S Y
      activeNode kappa T hcard hD (rNew := rNew) hwindow).EqIdx := by
  dsimp [sumcheckCoefficientCurveMultiLinearizationSourceSystem,
    multiLinearizationSourceSystem]
  infer_instance

instance sumcheckCoefficientCurveMultiLinearizationSourceSystem_eqIdxNonempty
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    Nonempty (sumcheckCoefficientCurveMultiLinearizationSourceSystem H S Y
      activeNode kappa T hcard hD (rNew := rNew) hwindow).EqIdx := by
  dsimp [sumcheckCoefficientCurveMultiLinearizationSourceSystem,
    multiLinearizationSourceSystem]
  infer_instance

instance sumcheckCoefficientCurveMultiLinearizationGlobalSystem_eqIdxFintype
    {n k : ℕ} {OldEq : Type} [Fintype OldEq]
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
    Fintype (sumcheckCoefficientCurveMultiLinearizationGlobalSystem H S Y
      activeNode kappa T hcard hD hwindow).EqIdx := by
  dsimp [sumcheckCoefficientCurveMultiLinearizationGlobalSystem,
    multiLinearizationGlobalSystem]
  infer_instance

instance sumcheckCoefficientCurveMultiLinearizationGlobalSystem_eqIdxNonempty
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    Nonempty (sumcheckCoefficientCurveMultiLinearizationGlobalSystem H S Y
      activeNode kappa T hcard hD hwindow).EqIdx := by
  dsimp [sumcheckCoefficientCurveMultiLinearizationGlobalSystem,
    multiLinearizationGlobalSystem]
  infer_instance

/-! ### The concrete conjunction and full-coefficient targets -/

/-- The concrete three-residual conjunction obtained from the coefficient
family.  Its active and core data are exactly those of the multi-active global
system; only the three tagged linearization predicates are made explicit. -/
noncomputable abbrev sumcheckCoefficientCurveMultiLinearizationConjunctionSystem
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    RestrictedConjunctionSystem (F := F) :=
  multiLinearizationConjunctionSystem
    (D := Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (Act := sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (Eq :=
      (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) × (Fin 2 → F))
    (CoreIdx := SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
    T hD
    (fun p => p.1.1)
    (fun p => sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2 p.1.2 p.2)
    (fun p core =>
      (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
        p.1.2 p.1.1.2 p.2).eval core)
    (fun _ => curveExtensionDomain k 1 rNew hwindow)
    (fun e => sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)
    hwindow

/-- Proposition 3.7's concrete full-coefficient output for the multi-active
coefficient family. -/
noncomputable abbrev sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    RestrictedEqSystem F :=
  RestrictedConjunctionSystem.fullCoeffSystem
    (sumcheckCoefficientCurveMultiLinearizationConjunctionSystem H S Y
      activeNode kappa T hcard hD hwindow)

/-- Forget the coefficient vector and view a full-coefficient assignment at the
concrete multi-active target as an assignment of the global target system. -/
def sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toGlobalAssignment
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    (a : (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
      activeNode kappa T hcard hD hwindow).Assignment) :
    (sumcheckCoefficientCurveMultiLinearizationGlobalSystem H S Y activeNode
      kappa T hcard hD hwindow).Assignment :=
  { active := a.active
    core := a.core }

/-- The concrete full-coefficient system loses exactly the generic
`1 / |F|` coefficient-fiber term when compared with its multi-active global
conjunction target. -/
theorem sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_satFrac_le
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    (a : (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
      activeNode kappa T hcard hD hwindow).Assignment) :
    a.satFrac ≤
      (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toGlobalAssignment
        H S Y activeNode kappa T hcard hD hwindow a).satFrac +
        1 / (Fintype.card F : ℝ) := by
  have h := RestrictedConjunctionSystem.fullCoeffSystem_satFrac_le
    (sumcheckCoefficientCurveMultiLinearizationConjunctionSystem H S Y
      activeNode kappa T hcard hD hwindow) a
  calc
    a.satFrac ≤
        (sumcheckCoefficientCurveMultiLinearizationConjunctionSystem H S Y
          activeNode kappa T hcard hD hwindow).satFrac a.active a.core +
          1 / (Fintype.card F : ℝ) := h
    _ =
        (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toGlobalAssignment
          H S Y activeNode kappa T hcard hD hwindow a).satFrac +
          1 / (Fintype.card F : ℝ) := by
      exact congrArg (fun z : ℝ => z + 1 / (Fintype.card F : ℝ))
        (by
          simpa only [sumcheckCoefficientCurveMultiLinearizationConjunctionSystem,
            sumcheckCoefficientCurveMultiLinearizationGlobalSystem,
            sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toGlobalAssignment] using
            (multiLinearizationConjunctionSystem_satFrac_eq_globalSystem_satFrac
              (D := Fintype.card
                (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
              (Act := sumcheckCoefficientEquationIndex (F := F) n OldEq)
              (Eq :=
                (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
                  (Fin 2 → F))
              (CoreIdx :=
                SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
              (rNew := rNew)
              T hD (fun p => p.1.1)
              (fun p => sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2
                p.1.2 p.2)
              (fun p core =>
                (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
                  p.1.2 p.1.1.2 p.2).eval core)
              (fun _ => curveExtensionDomain k 1 rNew hwindow)
              (fun e => sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)
              hwindow
              { active := a.active, core := a.core }))

/-- A fully satisfying assignment of the concrete multi-active global target
extends to a fully satisfying assignment after full-coefficient replacement.
The proof works with the event that all three tagged equations hold jointly, before the
coefficient vector is introduced. -/
theorem sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_complete_of_global_satFrac_eq_one
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    (a : (sumcheckCoefficientCurveMultiLinearizationGlobalSystem H S Y
      activeNode kappa T hcard hD hwindow).Assignment)
    (ha : a.satFrac = 1) :
    ∃ a' : (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
      activeNode kappa T hcard hD hwindow).Assignment,
      a'.satFrac = 1 := by
  classical
  obtain ⟨_, hfull⟩ := satFrac_eq_one_elim a ha
  let a' : (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
      activeNode kappa T hcard hD hwindow).Assignment :=
    { active := a.active
      core := a.core }
  have hfully :
      (sumcheckCoefficientCurveMultiLinearizationConjunctionSystem H S Y
        activeNode kappa T hcard hD hwindow).fullySat a'.active a'.core := by
    apply (multiLinearizationConjunctionSystem_fullySat_iff_global
      (D := Fintype.card
        (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
      (Act := sumcheckCoefficientEquationIndex (F := F) n OldEq)
      (Eq :=
        (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
          (Fin 2 → F))
      (CoreIdx :=
        SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
      T hD (fun p => p.1.1)
      (fun p => sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2
        p.1.2 p.2)
      (fun p core =>
        (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
          p.1.2 p.1.1.2 p.2).eval core)
      (fun _ => curveExtensionDomain k 1 rNew hwindow)
      (fun e => sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)
      hwindow a'.active a'.core).mpr
    intro p
    exact hfull p
  have hcoeff := RestrictedConjunctionSystem.fullCoeffSystem_satisfies_of_fullySat
    (sumcheckCoefficientCurveMultiLinearizationConjunctionSystem H S Y
      activeNode kappa T hcard hD hwindow) a'.active a'.core hfully
  refine ⟨a', ?_⟩
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card
      (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
        activeNode kappa T hcard hD hwindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  have hall : ((Finset.univ : Finset
      (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
        activeNode kappa T hcard hD hwindow).EqIdx).filter
      (fun e =>
        (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
          activeNode kappa T hcard hD hwindow).evalEq e a'.active a'.core = 0)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro e _
    exact hcoeff e
  rw [hall, Finset.card_univ, div_self (by exact_mod_cast hne)]

/-- Forget both the coefficient vector and the new active slots in a
full-coefficient assignment. -/
def sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toSourceAssignment
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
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
    (a : (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
      activeNode kappa T hcard hD hwindow).Assignment) :
    (sumcheckCoefficientCurveMultiLinearizationSourceSystem H S Y activeNode
      kappa T hcard hD (rNew := rNew) hwindow).Assignment :=
  { active := fun i => a.active (Sum.inl i)
    core := a.core }

/-- The two quantitative losses compose at the concrete source
system: full-coefficient replacement costs `1 / |F|`, and the multi-active
linearization restriction costs `eta`. -/
theorem sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_restriction
    {n k : ℕ} {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    {rNew Rlin Rcurve : ℕ} (hwindow : 1 ≤ rNew)
    (hscale : 2 * rNew ≤ Rlin) (hscalar : rNew + 1 ≤ Rlin)
    (hleft : T.card - 1 ≤ Rcurve)
    (hright : rNew *
      (Fintype.card (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) - 1) ≤
      Rcurve)
    {eta gamma : ℝ} (heta : 0 < eta)
    (hthreshold : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) ≤ eta)
    (hlinerror : (Rlin : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (hcurveerror : (Rcurve : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (a : (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem H S Y
      activeNode kappa T hcard hD hwindow).Assignment)
    (hacc : gamma < a.satFrac) :
    gamma - (eta + 1 / (Fintype.card F : ℝ)) <
      (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toSourceAssignment
        H S Y activeNode kappa T hcard hD hwindow a).satFrac := by
  have hGamma : ∀ e i,
      (sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard i).totalDegree ≤
        Fintype.card (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) - 1 := by
    intro e i
    exact sumcheckCoefficientCurveActiveGamma_degree H S Y activeNode e T hcard i
  have hglobal : gamma - 1 / (Fintype.card F : ℝ) <
      (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toGlobalAssignment
        H S Y activeNode kappa T hcard hD hwindow a).satFrac := by
    have hbound := sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_satFrac_le
      H S Y activeNode kappa T hcard hD hwindow a
    linarith
  have hsource := multiLinearizationGlobalSystem_restriction
    (D := Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (Act := sumcheckCoefficientEquationIndex (F := F) n OldEq)
    (Eq :=
      (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
        (Fin 2 → F))
    (CoreIdx :=
      SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
    (rNew := rNew) (Rlin := Rlin) (Rcurve := Rcurve)
    T hD (fun p => p.1.1)
    (fun p => sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2
      p.1.2 p.2)
    (fun p core =>
      (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
        p.1.2 p.1.1.2 p.2).eval core)
    (fun _ => curveExtensionDomain k 1 rNew hwindow)
    (fun e => sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)
    hGamma hscale hscalar hleft
    (fun _ => by simpa [curveExtensionDomain] using hright)
    heta hthreshold hlinerror hcurveerror hwindow
    (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toGlobalAssignment
      H S Y activeNode kappa T hcard hD hwindow a) hglobal
  have htransport :
      (multiLinearizationGlobalSystem_sourceAssignment
        (D := Fintype.card
          (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
        (Act := sumcheckCoefficientEquationIndex (F := F) n OldEq)
        (Eq :=
          (sumcheckCoefficientEquationIndex (F := F) n OldEq × F) ×
            (Fin 2 → F))
        (CoreIdx :=
          SumcheckCoefficientCurveGlobalCoreRead (F := F) (n := n) OldEq)
        T hD (fun p => p.1.1)
        (fun p => sumcheckCoefficientCurveActiveCoefficient H S p.1.1.2
          p.1.2 p.2)
        (fun p core =>
          (sumcheckCoefficientCurveGlobalCoreLinearForm H kappa p.1.1
            p.1.2 p.1.1.2 p.2).eval core)
        (fun _ => curveExtensionDomain k 1 rNew hwindow)
        (fun e => sumcheckCoefficientCurveActiveGamma H S Y activeNode e T hcard)
        hwindow
        (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toGlobalAssignment
          H S Y activeNode kappa T hcard hD hwindow a)).satFrac =
      (sumcheckCoefficientCurveMultiLinearizationFullCoeffSystem_toSourceAssignment
        H S Y activeNode kappa T hcard hD hwindow a).satFrac := by
    rfl
  rw [htransport] at hsource
  linarith

/-- The full coefficient equation is evaluated by the concrete specialization
of the multi-active source system, via the equation-indexed interpolation identity. The active
LDFs of different equations stay distinct and the core assignment is used in full. -/
theorem sumcheckCoefficientCurveFullCoeff_eval_eq_multiLinearizationSourceSystem
    {n r rNew k : ℕ} {OldEq : Type} [Fintype OldEq]
    (H S : Finset F) (Y : S ↪ (Fin k → H))
    (activeNode : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin (Fintype.card (SumcheckCoefficientTerm (F := F) (n + 1) H)) → S)
    (Gamma : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      Fin ((n + 1) + 1) → MvPolynomial (Fin 1) F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (e : sumcheckCoefficientEquationIndex (F := F) n OldEq) (t : F)
    (lambda : Fin 2 → F)
    (shared : LDF F (n + 1) r)
    (old : sumcheckCoefficientEquationIndex (F := F) n OldEq →
      LDF F ((n + 1) + 1) r)
    (new : sumcheckCoefficientEquationIndex (F := F) n OldEq → LDF F k rNew)
    (core : OldEq → F)
    (T : Finset F)
    (hcard : T.card = Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S))
    (hD : Fintype.card
      (SumcheckCoefficientCurveActiveRead (F := F) (n + 1) H S) ≤ T.card)
    (hwindow : 1 ≤ rNew) :
    lambda 0 *
        MvPolynomial.eval
          (fun j => (new e).eval
            (curveExtensionFieldEmbedding Y (activeNode e j)))
          (sumcheckCoefficientPolynomial H (kappa e.1.1)
            e.1.2 e.2 shared (core e.1.1)) +
      lambda 1 * ((∑ i : S, curveInterpolationCoefficient S t i *
            (new e).eval (curveExtensionFieldEmbedding Y i)) -
          (old e).eval (fun j =>
            MvPolynomial.eval (fun _ : Fin 1 => t) (Gamma e j))) =
      (sumcheckCoefficientCurveMultiLinearizationSourceSystem H S Y activeNode
        kappa T hcard hD (rNew := rNew) hwindow).evalEq ((e, t), lambda) new
        (sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core) := by
  change _ =
    (sumcheckCoefficientCurveLinearizationSourceSystem H S Y activeNode kappa
      T hcard hD (rNew := rNew) hwindow).evalEq ((e, t), lambda) new
      (sumcheckCoefficientCurveGlobalCoreReadValue Gamma shared old core)
  exact sumcheckCoefficientCurveFullCoeff_eval_eq_linearizationSourceFamily
    H S Y activeNode Gamma kappa e t lambda shared old new core T hcard hD
      hwindow

end MultiActive

end
end
end PCP.DFKRS
