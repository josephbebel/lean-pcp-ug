import PCP.DFKRS.Linearization.System
import PCP.DFKRS.MainReduction

/-!
# DFKRS §5.9: the linearization system over all old equations

Part of §5.9 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS), "PCP characterizations of NP, towards
a polynomially-small error-probability". `linearizationUniformizationSystem` linearizes one old
equation with the old low-degree function (LDF) `g` held fixed. Here `g` stays an assignment
variable: the source system `linearizationSourceSystem` has one active domain carrying `g`, and
the target `linearizationGlobalSystem` has two active domains, the old LDF `g` and the new linear
LDF `f`, with equations indexed by `(old equation, x, y, t)`.

The target's satisfied fraction is the average over old equations of the one-equation conjunction
fractions (`linearizationGlobalSystem_satFrac_eq_fiberAvg`). Completeness
(`linearizationGlobalSystem_complete`) uses the linear encoding of `g`. Restriction
(`linearizationGlobalSystem_restriction`) passes from acceptance `> γ` of the target to acceptance
`> γ - η` of the source: by `claim34_potential_fraction_gt_of_global_acceptance`, more than a
`γ - η` fraction of old equations have conjunction acceptance above `η`, and the one-equation
restriction theorem `linearizationUniformConjunction_restriction_of_degree` shows that each of them
is satisfied by `g`.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Global

variable {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]

/-! ### The source and target systems -/

/-- The source system: one active domain carrying the old LDF `g`, a trivial core, and for each
old equation `e` the residual `∑ i, αₑ i · g(Γ(sᵢ)) - coreValue e`, where `sᵢ` is the `i`-th node
of `S`. -/
def linearizationSourceSystem {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F) :
    RestrictedEqSystem F where
  ActIdx := Unit
  activeDomain := fun _ => oldDomain
  CoreIdx := Unit
  EqIdx := OldEq
  evalEq := fun e active _ =>
    (∑ i : Fin D, alpha e i *
      (active ()).eval (fun j => MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) -
      coreValue e
  activeDep := fun _ => 1
  coreDep := fun _ => 0

/-- The target system over all old equations. The left active domain carries the old LDF `g`, the
right one the new LDF `f` on the full `F^S.card` cube; the equation `(e, (x, y, t))` is `0` exactly
when the uniform conjunction for the old equation `e` holds at `(x, y, t)`, and `1` otherwise. -/
noncomputable def linearizationGlobalSystem {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) : RestrictedEqSystem F := by
  classical
  exact
    { ActIdx := Sum Unit Unit
      activeDomain := fun i =>
        match i with
        | Sum.inl _ => oldDomain
        | Sum.inr _ => linearizationRepresentationDomain S rNew hwindow
      CoreIdx := Unit
      EqIdx := OldEq × linearizationConjunctionIndex S
      evalEq := fun p active _ =>
        if linearizationUniformConjunctionSatisfied S hD (alpha p.1)
            (coreValue p.1) (active (Sum.inr ())) (active (Sum.inl ())) Γ p.2 then
          0
        else
          1
      activeDep := fun _ => 2
      coreDep := fun _ => 0 }

instance linearizationSourceSystem_eqIdxFintype {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F) :
    Fintype (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).EqIdx := by
  dsimp [linearizationSourceSystem]
  infer_instance

instance linearizationSourceSystem_eqIdxNonempty {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F) :
    Nonempty (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).EqIdx := by
  dsimp [linearizationSourceSystem]
  infer_instance

instance linearizationGlobalSystem_eqIdxFintype {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    Fintype (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).EqIdx := by
  dsimp [linearizationGlobalSystem]
  infer_instance

instance linearizationGlobalSystem_eqIdxNonempty {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    Nonempty (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).EqIdx := by
  dsimp [linearizationGlobalSystem]
  infer_instance

omit [Fintype F] [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem linearizationSourceSystem_activeDep {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F) (e) :
    (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).activeDep e = 1 := by
  rfl

omit [Fintype F] [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem linearizationSourceSystem_coreDep {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F) (e) :
    (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).coreDep e = 0 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem linearizationGlobalSystem_activeDep {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) (e) :
    (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).activeDep e = 2 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem linearizationGlobalSystem_coreDep {D : ℕ} (S : Finset F)
    (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) (e) :
    (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).coreDep e = 0 := by
  rfl

omit [Fintype F] [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem linearizationSourceSystem_evalEq_eq_zero_iff {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (e : OldEq)
    (a : (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).Assignment) :
    (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).evalEq e
        a.active a.core = 0 ↔
      (∑ i : Fin D, alpha e i *
        (a.active ()).eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 =>
            ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) = coreValue e := by
  change (_ - coreValue e = 0) ↔ _
  exact sub_eq_zero

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem linearizationGlobalSystem_evalEq_eq_zero_iff {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (p : OldEq × linearizationConjunctionIndex S)
    (a : (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).Assignment) :
    (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).evalEq p
        a.active a.core = 0 ↔
      linearizationUniformConjunctionSatisfied S hD (alpha p.1) (coreValue p.1)
        (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p.2 := by
  classical
  change (if linearizationUniformConjunctionSatisfied S hD (alpha p.1)
      (coreValue p.1) (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p.2 then
      (0 : F) else 1) = 0 ↔ _
  by_cases hp : linearizationUniformConjunctionSatisfied S hD (alpha p.1)
      (coreValue p.1) (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p.2
  · simp [hp]
  · simp [hp]

/-! ### Exact finite averaging -/

omit [Fintype F] in
theorem linearizationSourceSystem_satFrac_eq_eventProb {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (a : (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).Assignment) :
    a.satFrac = Probability.eventProb
      (fun e : OldEq =>
        (∑ i : Fin D, alpha e i *
          (a.active ()).eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) =
          coreValue e) := by
  classical
  let _ : DecidablePred (fun e : OldEq =>
      (∑ i : Fin D, alpha e i *
        (a.active ()).eval (fun j => MvPolynomial.eval
          (fun _ : Fin 1 =>
            ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) =
        coreValue e) := Classical.decPred _
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).EqIdx =
      Fintype.card OldEq := rfl
  have hne : Fintype.card
      (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  exact linearizationSourceSystem_evalEq_eq_zero_iff
    S hD alpha coreValue oldDomain Γ e a

theorem linearizationGlobalSystem_satFrac_eq_eventProb {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (a : (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).Assignment) :
    a.satFrac = Probability.eventProb
      (fun p : OldEq × linearizationConjunctionIndex S =>
        linearizationUniformConjunctionSatisfied S hD (alpha p.1) (coreValue p.1)
          (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p.2) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).EqIdx =
      Fintype.card (OldEq × linearizationConjunctionIndex S) := rfl
  have hne : Fintype.card
      (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  exact linearizationGlobalSystem_evalEq_eq_zero_iff
    S hD alpha coreValue oldDomain Γ hwindow p a

/-- The satisfied fraction of the target system is the average, over old equations `e`, of the
probability over `(x, y, t)` that the uniform conjunction for `e` holds. -/
theorem linearizationGlobalSystem_satFrac_eq_fiberAvg {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (a : (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).Assignment) :
    a.satFrac = Probability.avg (fun e : OldEq =>
      Probability.eventProb (fun p : linearizationConjunctionIndex S =>
        linearizationUniformConjunctionSatisfied S hD (alpha e) (coreValue e)
          (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p)) := by
  rw [linearizationGlobalSystem_satFrac_eq_eventProb
    S hD alpha coreValue oldDomain Γ hwindow a]
  rw [Probability.eventProb_prod_eq_avg_right]

/-- The source assignment obtained from a target assignment by keeping its old LDF component. -/
def linearizationGlobalSystem_sourceAssignment {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew : ℕ} (hwindow : 1 ≤ rNew)
    (a : (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).Assignment) :
    (linearizationSourceSystem S hD alpha coreValue oldDomain Γ).Assignment :=
  { active := fun _ => a.active (Sum.inl ())
    core := fun _ => 0 }

/-! ### Completeness -/

/-- Completeness: if `g` satisfies every old equation and the degree conditions `deg Γᵢ ≤ D - 1`,
`deg g · (D - 1) ≤ |S| - 1` hold, then some assignment (namely `g` together with its linear
encoding) satisfies every equation of the target system. -/
theorem linearizationGlobalSystem_complete {D : ℕ}
    (S : Finset F) (hS : S.Nonempty) (hD : D ≤ S.card)
    (alpha : OldEq → Fin D → F) (coreValue : OldEq → F)
    (oldDomain : Domain F)
    (g : LDF F oldDomain.dim oldDomain.upperDeg)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D - 1)
    (hdegree : oldDomain.upperDeg * (D - 1) ≤ S.card - 1)
    (hOld : ∀ e : OldEq, (∑ i : Fin D, alpha e i *
      g.eval (fun j => MvPolynomial.eval
        (fun _ : Fin 1 =>
          ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) = coreValue e)
    {rNew : ℕ} (hwindow : 1 ≤ rNew) :
    ∃ a : (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).Assignment,
      a.satFrac = 1 := by
  classical
  let f : LDF F S.card rNew :=
    (linearizationEncodingLDF S g Γ).ofLE hwindow
  let a : (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).Assignment :=
    { active := fun i =>
        match i with
        | Sum.inl _ => g
        | Sum.inr _ => f
      core := fun _ => 0 }
  refine ⟨a, ?_⟩
  rw [linearizationGlobalSystem_satFrac_eq_eventProb
    S hD alpha coreValue oldDomain Γ hwindow a]
  have hall : ∀ p : OldEq × linearizationConjunctionIndex S,
      linearizationUniformConjunctionSatisfied S hD (alpha p.1) (coreValue p.1)
        (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p.2 := by
    intro p
    have h := linearizationUniformConjunction_extension_of_sub_one
      S hS hD (alpha p.1) (coreValue p.1) g Γ hΓ hdegree (hOld p.1) p.2
    change
      (f.eval (linearizationActivePoint S hD (alpha p.1)) = coreValue p.1) ∧
        (f.eval (linearizationBasisPoint S p.2.1) =
          g.eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 => p.2.1) (Γ j))) ∧
        linearizationVerifierEvent f (Fin.cons p.2.2.2 p.2.2.1)
    rcases h with ⟨h0, h1, h2⟩
    refine ⟨?_, ?_, ?_⟩
    · change (linearizationEncodingLDF S g Γ).eval
        (linearizationActivePoint S hD (alpha p.1)) = coreValue p.1
      exact h0
    · change (linearizationEncodingLDF S g Γ).eval
        (linearizationBasisPoint S p.2.1) =
          g.eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 => p.2.1) (Γ j))
      exact h1
    · exact h2
  have hevent : (fun p : OldEq × linearizationConjunctionIndex S =>
      linearizationUniformConjunctionSatisfied S hD (alpha p.1) (coreValue p.1)
        (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p.2) =
      (fun _ => True) := by
    funext p
    exact propext ⟨fun _ => True.intro, fun _ => hall p⟩
  rw [hevent]
  have hindicator : Probability.propIndicator (True : Prop) = (1 : ℝ) := by
    simp [Probability.propIndicator]
  exact (Probability.eventProb_const
    (Ω := OldEq × linearizationConjunctionIndex S) True).trans hindicator

/-! ### Restriction and the global fiber threshold -/

/-- Restriction: if an assignment of the target system has satisfied fraction `> γ`, then its old
LDF component satisfies more than a `γ - η` fraction of the source equations, provided
`|F|^{-1/2} ≤ η` and the degree and error hypotheses of
`linearizationUniformConjunction_restriction_of_degree` hold. -/
theorem linearizationGlobalSystem_restriction {D : ℕ}
    (S : Finset F) (hD : D ≤ S.card) (alpha : OldEq → Fin D → F)
    (coreValue : OldEq → F) (oldDomain : Domain F)
    (Γ : Fin oldDomain.dim → MvPolynomial (Fin 1) F)
    {rNew Rlin Rcurve : ℕ}
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D - 1)
    (hscale : 2 * rNew ≤ Rlin) (hscalar : rNew + 1 ≤ Rlin)
    (hleft : S.card - 1 ≤ Rcurve)
    (hright : oldDomain.upperDeg * (D - 1) ≤ Rcurve)
    {η γ : ℝ} (hη : 0 < η)
    (hthreshold : (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2) ≤ η)
    (hlinerror : (Rlin : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (hcurveerror : (Rcurve : ℝ) / (Fintype.card F : ℝ) <
      (Fintype.card F : ℝ) ^ (-(1 : ℝ) / 2))
    (hwindow : 1 ≤ rNew)
    (a : (linearizationGlobalSystem S hD alpha coreValue oldDomain Γ hwindow).Assignment)
    (hacc : γ < a.satFrac) :
    γ - η <
      (linearizationGlobalSystem_sourceAssignment S hD alpha coreValue oldDomain Γ
        hwindow a).satFrac := by
  let Sat : OldEq → linearizationConjunctionIndex S → Prop := fun e p =>
    linearizationUniformConjunctionSatisfied S hD (alpha e) (coreValue e)
      (a.active (Sum.inr ())) (a.active (Sum.inl ())) Γ p
  have hacc' : γ < Probability.eventProb
      (fun p : OldEq × linearizationConjunctionIndex S => Sat p.1 p.2) := by
    rw [← linearizationGlobalSystem_satFrac_eq_eventProb
      S hD alpha coreValue oldDomain Γ hwindow a]
    exact hacc
  have hpotential : γ - η < Probability.eventProb
      (fun e : OldEq => η < Probability.eventProb (fun p => Sat e p)) :=
    claim34_potential_fraction_gt_of_global_acceptance Sat hη.le hacc'
  have hsource : ∀ e : OldEq,
      η < Probability.eventProb (fun p : linearizationConjunctionIndex S => Sat e p) →
        (∑ i : Fin D, alpha e i *
          (a.active (Sum.inl ())).eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) =
          coreValue e := by
    intro e he
    exact linearizationUniformConjunction_restriction_of_degree
      S hD (alpha e) (coreValue e) (a.active (Sum.inr ()))
      (a.active (Sum.inl ())) Γ hΓ hscale hscalar hleft hright hη
      hthreshold hlinerror hcurveerror (le_of_lt he)
  have hsourceEvent :
      Probability.eventProb
        (fun e : OldEq => η < Probability.eventProb (fun p => Sat e p)) ≤
      Probability.eventProb (fun e : OldEq =>
        (∑ i : Fin D, alpha e i *
          (a.active (Sum.inl ())).eval (fun j => MvPolynomial.eval
            (fun _ : Fin 1 =>
              ((Finset.equivFin S).symm (Fin.castLE hD i) : F)) (Γ j))) =
            coreValue e) := by
    apply Probability.eventProb_mono
    intro e he
    exact hsource e he
  rw [linearizationSourceSystem_satFrac_eq_eventProb
    S hD alpha coreValue oldDomain Γ
    (linearizationGlobalSystem_sourceAssignment S hD alpha coreValue oldDomain Γ
      hwindow a)] at ⊢
  exact lt_of_lt_of_le hpotential hsourceEvent

end Global

end
end
end PCP.DFKRS
