import PCP.DFKRS.Arithmetization.GlobalSystem

/-!
# DFKRS §5.2: conjunction-to-equation system representation

The representation procedures in §5.7--§5.9 produce a fixed family of
conjunction residuals for every old equation.  Proposition 3.7 is applied to
each such fiber, not to the whole system after its equation and local-point
indices have been erased.  This file records that concrete finite-field step:
the residual tag remains part of the source fiber, and the output indexes the
same fiber together with every full coefficient vector.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### A residual conjunction family -/

/-- A uniform family of finite conjunctions over the active/core variables of
 a restricted system.  `ResidualIdx` is the common equation index inside one
 conjunction.  The dependency fields are carried because the resulting
 full-coefficient system is the output of the §5.2 system-representation
 algorithm, not only a probability predicate. -/
structure RestrictedConjunctionSystem where
  ActIdx : Type
  activeDomain : ActIdx → Domain F
  CoreIdx : Type
  ConjIdx : Type
  [conjFintype : Fintype ConjIdx]
  [conjNonempty : Nonempty ConjIdx]
  ResidualIdx : Type
  [residualFintype : Fintype ResidualIdx]
  [residualNonempty : Nonempty ResidualIdx]
  [residualDecidableEq : DecidableEq ResidualIdx]
  evalResidual : ConjIdx → ResidualIdx →
    (∀ i : ActIdx, LDF F (activeDomain i).dim (activeDomain i).upperDeg) →
    (CoreIdx → F) → F
  activeDep : ConjIdx → ResidualIdx → ℕ
  coreDep : ConjIdx → ResidualIdx → ℕ

attribute [instance] RestrictedConjunctionSystem.conjFintype
  RestrictedConjunctionSystem.conjNonempty
  RestrictedConjunctionSystem.residualFintype
  RestrictedConjunctionSystem.residualNonempty
  RestrictedConjunctionSystem.residualDecidableEq

namespace RestrictedConjunctionSystem

/-- The conjunction event at a fixed active/core assignment. -/
def fullySat (Φ : RestrictedConjunctionSystem (F := F))
    (active : ∀ i : Φ.ActIdx,
      LDF F (Φ.activeDomain i).dim (Φ.activeDomain i).upperDeg)
    (core : Φ.CoreIdx → F) : Prop :=
  ∀ c r, Φ.evalResidual c r active core = 0

/-- The fraction of conjunctions satisfied at a fixed active/core assignment. -/
def satFrac (Φ : RestrictedConjunctionSystem (F := F))
    (active : ∀ i : Φ.ActIdx,
      LDF F (Φ.activeDomain i).dim (Φ.activeDomain i).upperDeg)
    (core : Φ.CoreIdx → F) : ℝ :=
  Probability.eventProb (fun c : Φ.ConjIdx =>
    ∀ r, Φ.evalResidual c r active core = 0)

/-! ### Full-coefficient replacement -/

/-- The linear functional induced by one conjunction's residual vector. -/
def linearCombination (Φ : RestrictedConjunctionSystem (F := F))
    (v : Φ.ResidualIdx → F) : (Φ.ResidualIdx → F) →ₗ[F] F where
  toFun c := ∑ r, c r * v r
  map_add' c d := by
    calc
      (∑ r, (c r + d r) * v r) =
          ∑ r, (c r * v r + d r * v r) := by
        apply Finset.sum_congr rfl
        intro r _
        rw [add_mul]
      _ = ∑ r, c r * v r + ∑ r, d r * v r := Finset.sum_add_distrib
  map_smul' a c := by
    calc
      (∑ r, (a * c r) * v r) = ∑ r, a * (c r * v r) := by
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = a * ∑ r, c r * v r := by
        rw [Finset.mul_sum]

omit [Fintype F] in
/-- A nonzero residual vector gives a surjective coefficient functional. -/
theorem linearCombination_surjective (Φ : RestrictedConjunctionSystem (F := F))
    {v : Φ.ResidualIdx → F} (hv : v ≠ 0) :
    Function.Surjective (linearCombination Φ v) := by
  classical
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, v r₀ ≠ 0 := by
    by_contra h
    apply hv
    funext r
    by_contra hr
    apply h
    exact ⟨r, hr⟩
  intro z
  refine ⟨fun r => if r = r₀ then z / v r₀ else 0, ?_⟩
  change ∑ r, (if r = r₀ then z / v r₀ else 0) * v r = z
  rw [Finset.sum_eq_single r₀]
  · simp [hr₀]
  · intro b _hb hbr
    simp [hbr]
  · intro h
    exact (h (Finset.mem_univ r₀)).elim

theorem linearCombination_zero_prob (Φ : RestrictedConjunctionSystem (F := F))
    {v : Φ.ResidualIdx → F} (hv : v ≠ 0) :
    Probability.eventProb (fun c : Φ.ResidualIdx → F =>
      ∑ r, c r * v r = 0) = 1 / (Fintype.card F : ℝ) := by
  exact PCP.FiniteLinearAlgebra.eventProb_linearMap_eq_singleton
    (linearCombination Φ v) (linearCombination_surjective Φ hv) 0

/-- Proposition 3.7's full-coefficient output for one residual conjunction
 family.  The active/core variables are shared with the source family, while
 every `(conjunction, coefficient-vector)` is a separate output equation. -/
noncomputable def fullCoeffSystem (Φ : RestrictedConjunctionSystem (F := F)) :
    RestrictedEqSystem F where
  ActIdx := Φ.ActIdx
  activeDomain := Φ.activeDomain
  CoreIdx := Φ.CoreIdx
  EqIdx := Φ.ConjIdx × (Φ.ResidualIdx → F)
  evalEq := fun e active core =>
    ∑ r, e.2 r * Φ.evalResidual e.1 r active core
  activeDep := fun e => ∑ r, Φ.activeDep e.1 r
  coreDep := fun e => ∑ r, Φ.coreDep e.1 r

instance fullCoeffSystem_eqIdxFintype (Φ : RestrictedConjunctionSystem (F := F)) :
    Fintype (fullCoeffSystem Φ).EqIdx := by
  dsimp [fullCoeffSystem]
  infer_instance

instance fullCoeffSystem_eqIdxNonempty (Φ : RestrictedConjunctionSystem (F := F)) :
    Nonempty (fullCoeffSystem Φ).EqIdx := by
  dsimp [fullCoeffSystem]
  exact ⟨⟨Classical.choice (inferInstance : Nonempty Φ.ConjIdx), fun _ => 0⟩⟩

omit [Fintype F] in
theorem fullCoeffSystem_satisfies_of_fullySat
    (Φ : RestrictedConjunctionSystem (F := F))
    (active : ∀ i : Φ.ActIdx,
      LDF F (Φ.activeDomain i).dim (Φ.activeDomain i).upperDeg)
    (core : Φ.CoreIdx → F) (h : Φ.fullySat active core) :
    ∀ e : (fullCoeffSystem Φ).EqIdx,
      (fullCoeffSystem Φ).evalEq e active core = 0 := by
  intro e
  rcases e with ⟨c, coeff⟩
  change ∑ r, coeff r * Φ.evalResidual c r active core = 0
  exact Finset.sum_eq_zero (fun r _ => by rw [h c r, mul_zero])

theorem fullCoeffSystem_satFrac_eq_eventProb
    (Φ : RestrictedConjunctionSystem (F := F))
    (a : (fullCoeffSystem Φ).Assignment) :
    a.satFrac = Probability.eventProb
      (fun e : Φ.ConjIdx × (Φ.ResidualIdx → F) =>
        ∑ r, e.2 r * Φ.evalResidual e.1 r a.active a.core = 0) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hne : Fintype.card (fullCoeffSystem Φ).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  congr 1

/-- Full-coefficient replacement loses at most `1 / |F|` in the conjunction
 gap.  The proof averages the exact coefficient-fiber bound; it does not
 expand or discard the conjunction index. -/
theorem fullCoeffSystem_satFrac_le
    (Φ : RestrictedConjunctionSystem (F := F))
    (a : (fullCoeffSystem Φ).Assignment) :
    a.satFrac ≤ Φ.satFrac a.active a.core + 1 / (Fintype.card F : ℝ) := by
  classical
  rw [fullCoeffSystem_satFrac_eq_eventProb Φ a]
  rw [Probability.eventProb_prod_eq_avg_right]
  have hpoint : ∀ c : Φ.ConjIdx,
      Probability.eventProb (fun coeff : Φ.ResidualIdx → F =>
        ∑ r, coeff r * Φ.evalResidual c r a.active a.core = 0) ≤
        (if ∀ r, Φ.evalResidual c r a.active a.core = 0 then (1 : ℝ) else 0) +
          1 / (Fintype.card F : ℝ) := by
    intro c
    by_cases hfull : ∀ r, Φ.evalResidual c r a.active a.core = 0
    · have hevent : (fun coeff : Φ.ResidualIdx → F =>
          ∑ r, coeff r * Φ.evalResidual c r a.active a.core = 0) =
        (fun _ => True) := by
        funext coeff
        simp [hfull]
      rw [hevent, Probability.eventProb_const]
      simp [hfull, Probability.propIndicator]
    · have hv : (fun r : Φ.ResidualIdx =>
          Φ.evalResidual c r a.active a.core) ≠ 0 := by
        intro hz
        apply hfull
        intro r
        exact congrFun hz r
      rw [Φ.linearCombination_zero_prob hv]
      simp [hfull]
  calc
    Probability.avg (fun c : Φ.ConjIdx =>
        Probability.eventProb (fun coeff : Φ.ResidualIdx → F =>
          ∑ r, coeff r * Φ.evalResidual c r a.active a.core = 0)) ≤
      Probability.avg (fun c : Φ.ConjIdx =>
        (if ∀ r, Φ.evalResidual c r a.active a.core = 0 then (1 : ℝ) else 0) +
          1 / (Fintype.card F : ℝ)) :=
      Probability.avg_le_avg hpoint
    _ = Φ.satFrac a.active a.core + 1 / (Fintype.card F : ℝ) := by
      rw [Probability.avg_add, Probability.avg_const]
      unfold satFrac
      congr 1
      unfold Probability.eventProb
      apply congrArg Probability.avg
      funext c
      by_cases h : ∀ r, Φ.evalResidual c r a.active a.core = 0 <;> simp [h]

/-! ### The arithmetization fiber -/

instance sumcheckEquationTag_nonempty (d : ℕ) :
    Nonempty (SumcheckEquationTag d) :=
  ⟨SumcheckEquationTag.root⟩

/-- The root/path/leaf residual family of the global arithmetization system.
 Its conjunction index is `(old equation, leaf point)`, while the
 residual index is the complete `SumcheckEquationTag` family. -/
def sumcheckGlobalConjunctionSystem {OldEq : Type} [Fintype OldEq]
    [Nonempty OldEq] {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    RestrictedConjunctionSystem (F := F) where
  ActIdx := Unit ⊕ OldEq
  activeDomain := fun i =>
    match i with
    | Sum.inl _ => sumcheckDomain (F := F) (n + 1) s r hsourceWindow
    | Sum.inr _ => sumcheckDomain (F := F) ((n + 1) + 1)
        (2 * (n + 1) * s) r hwindow
  CoreIdx := OldEq
  ConjIdx := OldEq × (Fin (n + 1) → F)
  ResidualIdx := SumcheckEquationTag (n + 1)
  evalResidual := fun p tag active core =>
    sumcheckEquationValue H (kappa p.1) nodes hd tag p.2
      (active (Sum.inr p.1))
      (fun c =>
        match c with
        | Sum.inl _ => core p.1
        | Sum.inr y => (active (Sum.inl ())).eval y)
  activeDep := fun _ _ => 2
  coreDep := fun _ tag =>
    match tag with
    | .root => 1
    | .path _ => 0
    | .leaf => 1

theorem sumcheckGlobalConjunctionSystem_satFrac_eq_event
    {OldEq : Type} [Fintype OldEq] [Nonempty OldEq] {n s r : ℕ}
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (active : ∀ i : (sumcheckGlobalConjunctionSystem H kappa nodes hd
      hsourceWindow hwindow).ActIdx,
      LDF F ((sumcheckGlobalConjunctionSystem H kappa nodes hd
        hsourceWindow hwindow).activeDomain i).dim
        ((sumcheckGlobalConjunctionSystem H kappa nodes hd
          hsourceWindow hwindow).activeDomain i).upperDeg)
    (core : OldEq → F) :
    (sumcheckGlobalConjunctionSystem H kappa nodes hd
      hsourceWindow hwindow).satFrac active core =
      Probability.eventProb (fun p : OldEq × (Fin (n + 1) → F) =>
        sumcheckGlobalConjunctionSatisfied H kappa nodes hd
          (active (Sum.inl ())) (fun e => active (Sum.inr e)) core p.1 p.2) := by
  rfl

/-- The full-coefficient (§5.2) replacement of the arithmetization conjunction system
`sumcheckGlobalConjunctionSystem`. -/
noncomputable abbrev sumcheckGlobalCoefficientSystem {OldEq : Type}
    [Fintype OldEq] [Nonempty OldEq] {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    RestrictedEqSystem F :=
  RestrictedConjunctionSystem.fullCoeffSystem
    (sumcheckGlobalConjunctionSystem H kappa nodes hd hsourceWindow hwindow)

/-- For every assignment of `sumcheckGlobalCoefficientSystem`, the fraction of satisfied
equations is at most the probability that the corresponding assignment satisfies a random
`(old equation, point)` conjunction of the arithmetization, plus `1 / |F|`. -/
theorem sumcheckGlobalCoefficientSystem_satFrac_le {OldEq : Type}
    [Fintype OldEq] [Nonempty OldEq] {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (a : (sumcheckGlobalCoefficientSystem H kappa nodes hd
      hsourceWindow hwindow).Assignment) :
    a.satFrac ≤
      Probability.eventProb (fun p : OldEq × (Fin (n + 1) → F) =>
        sumcheckGlobalConjunctionSatisfied H kappa nodes hd
          (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2) +
        1 / (Fintype.card F : ℝ) := by
  have h := RestrictedConjunctionSystem.fullCoeffSystem_satFrac_le
    (sumcheckGlobalConjunctionSystem H kappa nodes hd hsourceWindow hwindow) a
  have hevent := sumcheckGlobalConjunctionSystem_satFrac_eq_event
    H kappa nodes hd hsourceWindow hwindow a.active a.core
  rw [hevent] at h
  exact h

/-- Completeness: an assignment satisfying every arithmetization conjunction satisfies every
equation of `sumcheckGlobalCoefficientSystem`. -/
theorem sumcheckGlobalCoefficientSystem_complete
    {OldEq : Type} [Fintype OldEq] [Nonempty OldEq] {n s r : ℕ}
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (active : ∀ i : (sumcheckGlobalCoefficientSystem H kappa nodes hd
      hsourceWindow hwindow).ActIdx,
      LDF F ((sumcheckGlobalCoefficientSystem H kappa nodes hd
        hsourceWindow hwindow).activeDomain i).dim
        ((sumcheckGlobalCoefficientSystem H kappa nodes hd
          hsourceWindow hwindow).activeDomain i).upperDeg)
    (core : OldEq → F)
    (hconj : ∀ p : OldEq × (Fin (n + 1) → F),
      sumcheckGlobalConjunctionSatisfied H kappa nodes hd
        (active (Sum.inl ())) (fun e => active (Sum.inr e)) core p.1 p.2) :
    ∀ e : (sumcheckGlobalCoefficientSystem H kappa nodes hd
      hsourceWindow hwindow).EqIdx,
      (sumcheckGlobalCoefficientSystem H kappa nodes hd
        hsourceWindow hwindow).evalEq e active core = 0 := by
  unfold sumcheckGlobalCoefficientSystem
  apply RestrictedConjunctionSystem.fullCoeffSystem_satisfies_of_fullySat
  intro c tag
  exact hconj c tag

end RestrictedConjunctionSystem

end
end
end PCP.DFKRS
