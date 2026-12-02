import PCP.DFKRS.Sumcheck
import PCP.DFKRS.Linearization.Uniformization

/-!
# DFKRS §5.9: the linearization system for one old equation

Part of §5.9 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP, towards
a polynomially-small error-probability". The uniform linearization family of one old equation is
indexed by the paper's choices `(x, y, t)`. This file presents it as a `RestrictedEqSystem`,
`linearizationUniformizationSystem`. The old low-degree function (LDF) `g`, the curve `Γ`, the
active coefficients `α` and the core value are fixed data; the only assignment variable is the new
LDF `f`. Each equation is the conjunction of the paper's three tagged equations and reads four
values of `f`.

The satisfied fraction is the probability of the conjunction over `(x, y, t)`
(`linearizationUniformizationSystem_satFrac_eq_eventProb`); completeness and restriction follow
from the corresponding statements for the uniform family in
`PCP.DFKRS.Linearization.Uniformization`.
`linearizationGlobalSystem` (in `PCP.DFKRS.Linearization.GlobalSystem`) combines these systems over
all old equations, with `g` as a variable.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### The generated one-equation system -/

/-- The `RestrictedEqSystem` of the uniform linearization of one old equation. Its single active
domain carries the new LDF `f` on the full `F^S.card` cube, its equations are indexed by
`(x, y, t)`, and the equation at `(x, y, t)` is `0` if the three-equation conjunction holds there
and `1` otherwise. -/
noncomputable def linearizationUniformizationSystem {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    {d rOld rNew : ℕ} (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (hwindow : 1 ≤ rNew) :
    RestrictedEqSystem F := by
  classical
  exact
    { ActIdx := Unit
      activeDomain := fun _ => linearizationRepresentationDomain S rNew hwindow
      CoreIdx := Unit
      EqIdx := linearizationConjunctionIndex S
      evalEq := fun p active _ =>
        if linearizationUniformConjunctionSatisfied S hD alpha coreValue
            (active ()) g Γ p then 0 else 1
      activeDep := fun _ => 4
      coreDep := fun _ => 0 }

instance linearizationUniformizationSystem_eqIdxFintype {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    {d rOld rNew : ℕ} (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (hwindow : 1 ≤ rNew) :
    Fintype (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).EqIdx := by
  dsimp [linearizationUniformizationSystem]
  infer_instance

instance linearizationUniformizationSystem_eqIdxNonempty {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    {d rOld rNew : ℕ} (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (hwindow : 1 ≤ rNew) :
    Nonempty (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).EqIdx := by
  dsimp [linearizationUniformizationSystem]
  infer_instance

@[simp] theorem linearizationUniformizationSystem_activeDep {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    {d rOld rNew : ℕ} (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (hwindow : 1 ≤ rNew)
    (p : (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).EqIdx) :
    (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).activeDep p = 4 := by
  change 4 = 4
  rfl

@[simp] theorem linearizationUniformizationSystem_coreDep {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    {d rOld rNew : ℕ} (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (hwindow : 1 ≤ rNew)
    (p : (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).EqIdx) :
    (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).coreDep p = 0 := by
  change 0 = 0
  rfl

@[simp] theorem linearizationUniformizationSystem_evalEq_eq_zero_iff {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    {d rOld rNew : ℕ} (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (hwindow : 1 ≤ rNew)
    (p : linearizationConjunctionIndex S)
    (a : (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).Assignment) :
    (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).evalEq p
        a.active a.core = 0 ↔
      linearizationUniformConjunctionSatisfied S hD alpha coreValue
        (a.active ()) g Γ p := by
  classical
  change (if linearizationUniformConjunctionSatisfied S hD alpha coreValue
      (a.active ()) g Γ p then (0 : F) else 1) = 0 ↔ _
  by_cases hp : linearizationUniformConjunctionSatisfied S hD alpha coreValue
      (a.active ()) g Γ p
  · simp [hp]
  · simp [hp]

/-! ### The satisfaction fraction as an event probability -/

/-- The generated system's satisfied fraction is exactly the uniform
conjunction event over `(x,y,t)`.  The denominator is nonzero because both
field coordinates in the index are nonempty. -/
theorem linearizationUniformizationSystem_satFrac_eq_eventProb {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : Fin D → F) (coreValue : F)
    {d rOld rNew : ℕ} (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (hwindow : 1 ≤ rNew)
    (a : (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).Assignment) :
    a.satFrac = Probability.eventProb
      (fun p : linearizationConjunctionIndex S =>
        linearizationUniformConjunctionSatisfied S hD alpha coreValue
          (a.active ()) g Γ p) := by
  classical
  let _ : DecidablePred (fun p :
      (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).EqIdx =>
        linearizationUniformConjunctionSatisfied S hD alpha coreValue
          (a.active ()) g Γ p) := Classical.decPred _
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).EqIdx =
      Fintype.card (linearizationConjunctionIndex S) := rfl
  have hne : Fintype.card
      (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).EqIdx ≠ 0 := by
    rw [hcardEq]
    exact Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  exact linearizationUniformizationSystem_evalEq_eq_zero_iff
    S hD alpha coreValue g Γ hwindow p a

/-! ### Extension -/

/-- Completeness: if `g` (of degree at most `s`) satisfies the old equation, `deg Γᵢ ≤ D - 1` and
`s · (D - 1) ≤ |S| - 1`, then the linear encoding `L_g`, viewed as an LDF of degree at most
`rNew`, satisfies every equation of the system. -/
theorem linearizationUniformizationSystem_complete {D : ℕ}
    (S : Finset F) (hS : S.Nonempty) (hD : D ≤ S.card)
    (alpha : Fin D → F) (coreValue : F)
    {d s rNew : ℕ} (g : LDF F d s)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D - 1)
    (hdegree : s * (D - 1) ≤ S.card - 1)
    (hOld : (∑ i : Fin D, alpha i *
      g.eval (fun j => MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) = coreValue)
    (hwindow : 1 ≤ rNew) :
    ∃ a : (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).Assignment,
      a.satFrac = 1 := by
  classical
  let f : LDF F S.card rNew :=
    (linearizationEncodingLDF S g Γ).ofLE hwindow
  let a : (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).Assignment :=
    { active := fun _ => f
      core := fun _ => 0 }
  refine ⟨a, ?_⟩
  rw [linearizationUniformizationSystem_satFrac_eq_eventProb
    S hD alpha coreValue g Γ hwindow a]
  have hall : ∀ p : linearizationConjunctionIndex S,
      linearizationUniformConjunctionSatisfied S hD alpha coreValue
        (a.active ()) g Γ p := by
    intro p
    have h := linearizationUniformConjunction_extension_of_sub_one
      S hS hD alpha coreValue g Γ hΓ hdegree hOld p
    change
      (f.eval (linearizationActivePoint S hD alpha) = coreValue) ∧
        (f.eval (linearizationBasisPoint S p.1) =
          g.eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 => p.1) (Γ j))) ∧
        linearizationVerifierEvent f (Fin.cons p.2.2 p.2.1)
    rcases h with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · change (linearizationEncodingLDF S g Γ).eval
        (linearizationActivePoint S hD alpha) = coreValue
      exact h0
    · change (linearizationEncodingLDF S g Γ).eval
        (linearizationBasisPoint S p.1) =
          g.eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 => p.1) (Γ j))
      exact h1
    · exact h2
  have hevent : (fun p : linearizationConjunctionIndex S =>
      linearizationUniformConjunctionSatisfied S hD alpha coreValue
        (a.active ()) g Γ p) = (fun _ => True) := by
    funext p
    exact propext ⟨fun _ => True.intro, fun _ => hall p⟩
  rw [hevent]
  have hindicator : Probability.propIndicator (True : Prop) = (1 : ℝ) := by
    simp [Probability.propIndicator]
  exact (Probability.eventProb_const (Ω := linearizationConjunctionIndex S) True).trans
    hindicator

/-! ### Restriction -/

/-- Restriction: if some assignment satisfies at least a `δ` fraction of the system, with
`0 < δ`, `|F|^{-1/2} ≤ δ` and the degree and error hypotheses of
`linearizationUniformConjunction_restriction_of_degree`, then `g` satisfies the old equation. -/
theorem linearizationUniformizationSystem_restriction {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : Fin D → F)
    (coreValue : F) {d rOld rNew Rlin Rcurve : ℕ}
    (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D - 1)
    (hscale : 2 * rNew ≤ Rlin) (hscalar : rNew + 1 ≤ Rlin)
    (hleft : S.card - 1 ≤ Rcurve) (hright : rOld * (D - 1) ≤ Rcurve)
    {δ : ℝ} (hδ : 0 < δ)
    (hthreshold : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) ≤ δ)
    (hlinerror : (Rlin : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (hcurveerror : (Rcurve : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (hwindow : 1 ≤ rNew)
    (a : (linearizationUniformizationSystem S hD alpha coreValue g Γ hwindow).Assignment)
    (hfrac : δ ≤ a.satFrac) :
    (∑ i : Fin D, alpha i *
      g.eval (fun j => MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) = coreValue := by
  rw [linearizationUniformizationSystem_satFrac_eq_eventProb
    S hD alpha coreValue g Γ hwindow a] at hfrac
  exact linearizationUniformConjunction_restriction_of_degree
    S hD alpha coreValue (a.active ()) g Γ hΓ hscale hscalar hleft hright
    hδ hthreshold hlinerror hcurveerror hfrac

end
end
end PCP.DFKRS
