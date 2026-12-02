import PCP.DFKRS.CurveExtension.Lemma58
import PCP.DFKRS.MainReduction

/-!
# DFKRS §5.8: global curve-extension system

The curve-extension representation procedure has the same system-level issue
as arithmetization: the old active LDF is shared by all old equations, while
the encoding LDF is equation-specific.  The target system of this file therefore keeps
the old LDF as one active variable and adds one curve-domain LDF for every equation.
The target equation indexed by `(e,x)` is the conjunction of the encoded old equation
and the curve verifier at `x`.

The source and target events are the paper's expressions

```
avg e, [psi_e(g on the active points) = 0]
avg (e,x), [encoded psi_e = 0 ∧ curve verifier_e(x)]
```

## Main results

* `curveExtensionGlobalSystem_complete`: a source assignment satisfying every old equation
  extends to a target assignment satisfying every target equation.
* `curveExtensionGlobalSystem_restriction`: target acceptance above `gamma` gives source
  acceptance above `gamma - eta`.  The proof is a heavy-fiber averaging step
  (`claim34_potential_fraction_gt_of_global_acceptance`) followed by the one-equation
  restriction `curveExtension_restriction` of Claims 5.19/5.20.
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Global

variable {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]

/-! ### Source and target systems -/

/-- The source system of the curve extension: one shared active LDF on
`curveExtensionDomain d sOld rOld`, and for each old equation `e` the value of `psi e` at
the evaluations of that LDF on the points `activePoint e`. -/
def curveExtensionSourceSystem {d sOld rOld m : ℕ}
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (hwindow : sOld ≤ rOld) : RestrictedEqSystem F where
  ActIdx := Unit
  activeDomain := fun _ => curveExtensionDomain (F := F) d sOld rOld hwindow
  CoreIdx := Unit
  EqIdx := OldEq
  evalEq := fun e active _ =>
    MvPolynomial.eval (fun j => (active ()).eval (activePoint e j)) (psi e)
  activeDep := fun _ => 1
  coreDep := fun _ => 0

/-- The target system of the curve extension.  Its active variables are the old LDF
(`Sum.inl ()`) and one curve-domain LDF per old equation (`Sum.inr e`); the equation
`(e, x)` is `0` exactly when `curveExtensionConjunctionSatisfied` holds at `x`, i.e. the
encoded old equation and the curve verifier at `x` both accept. -/
noncomputable def curveExtensionGlobalSystem
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew) :
    RestrictedEqSystem F := by
  classical
  exact
    { ActIdx := Unit ⊕ OldEq
      activeDomain := fun i =>
        match i with
        | Sum.inl _ => curveExtensionDomain (F := F) d sOld rOld hsourceWindow
        | Sum.inr _ => curveExtensionDomain (F := F) k sNew rNew hwindow
      CoreIdx := Unit
      EqIdx := OldEq × F
      evalEq := fun p active _ =>
        if curveExtensionConjunctionSatisfied
            (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
            (active (Sum.inl ())) (Gamma p.1) (active (Sum.inr p.1)) p.2 then
          0
        else
          1
      activeDep := fun _ => 2
      coreDep := fun _ => 0 }

instance curveExtensionSourceSystem_eqIdxFintype {d sOld rOld m : ℕ}
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (hwindow : sOld ≤ rOld) :
    Fintype (curveExtensionSourceSystem psi activePoint hwindow).EqIdx := by
  dsimp [curveExtensionSourceSystem]
  infer_instance

instance curveExtensionSourceSystem_eqIdxNonempty {d sOld rOld m : ℕ}
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (hwindow : sOld ≤ rOld) :
    Nonempty (curveExtensionSourceSystem psi activePoint hwindow).EqIdx := by
  dsimp [curveExtensionSourceSystem]
  infer_instance

instance curveExtensionGlobalSystem_eqIdxFintype
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew) :
    Fintype (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).EqIdx := by
  dsimp [curveExtensionGlobalSystem]
  infer_instance

instance curveExtensionGlobalSystem_eqIdxNonempty
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew) :
    Nonempty (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).EqIdx := by
  dsimp [curveExtensionGlobalSystem]
  infer_instance

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem curveExtensionSourceSystem_activeDep
    {d sOld rOld m : ℕ} (psi : OldEq → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (hwindow : sOld ≤ rOld) (e) :
    (curveExtensionSourceSystem psi activePoint hwindow).activeDep e = 1 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem curveExtensionSourceSystem_coreDep
    {d sOld rOld m : ℕ} (psi : OldEq → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (hwindow : sOld ≤ rOld) (e) :
    (curveExtensionSourceSystem psi activePoint hwindow).coreDep e = 0 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem curveExtensionGlobalSystem_activeDep
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew) (e) :
    (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).activeDep e = 2 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem curveExtensionGlobalSystem_coreDep
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew) (e) :
    (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).coreDep e = 0 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem curveExtensionSourceSystem_evalEq_eq_zero_iff
    {d sOld rOld m : ℕ} (psi : OldEq → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (hwindow : sOld ≤ rOld) (e : OldEq)
    (a : (curveExtensionSourceSystem psi activePoint hwindow).Assignment) :
    (curveExtensionSourceSystem psi activePoint hwindow).evalEq e a.active a.core = 0 ↔
      MvPolynomial.eval (fun j => (a.active ()).eval (activePoint e j)) (psi e) = 0 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem curveExtensionGlobalSystem_evalEq_eq_zero_iff
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew)
    (p : OldEq × F)
    (a : (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).Assignment) :
    (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).evalEq p a.active a.core = 0 ↔
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
        (a.active (Sum.inl ())) (Gamma p.1) (a.active (Sum.inr p.1)) p.2 := by
  classical
  change (if curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
      (a.active (Sum.inl ())) (Gamma p.1) (a.active (Sum.inr p.1)) p.2 then
      (0 : F) else 1) = 0 ↔ _
  by_cases hp : curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
      (a.active (Sum.inl ())) (Gamma p.1) (a.active (Sum.inr p.1)) p.2
  · simp [hp]
  · simp [hp]

/-! ### Satisfaction fractions as event probabilities -/

theorem curveExtensionSourceSystem_satFrac_eq_eventProb
    {d sOld rOld m : ℕ} (psi : OldEq → MvPolynomial (Fin m) F)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (hwindow : sOld ≤ rOld)
    (a : (curveExtensionSourceSystem psi activePoint hwindow).Assignment) :
    a.satFrac = Probability.eventProb (fun e : OldEq =>
      MvPolynomial.eval (fun j => (a.active ()).eval (activePoint e j)) (psi e) = 0) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (curveExtensionSourceSystem psi activePoint hwindow).EqIdx =
      Fintype.card OldEq := rfl
  have hne : Fintype.card
      (curveExtensionSourceSystem psi activePoint hwindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1

theorem curveExtensionGlobalSystem_satFrac_eq_eventProb
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew)
    (a : (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).Assignment) :
    a.satFrac = Probability.eventProb (fun p : OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
        (a.active (Sum.inl ())) (Gamma p.1) (a.active (Sum.inr p.1)) p.2) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (curveExtensionGlobalSystem S H Y psi activeNode Gamma
        hsourceWindow hwindow).EqIdx = Fintype.card (OldEq × F) := rfl
  have hne : Fintype.card
      (curveExtensionGlobalSystem S H Y psi activeNode Gamma
        hsourceWindow hwindow).EqIdx ≠ 0 := Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  exact curveExtensionGlobalSystem_evalEq_eq_zero_iff
    S H Y psi activeNode Gamma hsourceWindow hwindow p a

theorem curveExtensionGlobalSystem_satFrac_eq_fiberAvg
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew)
    (a : (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).Assignment) :
    a.satFrac = Probability.avg (fun e : OldEq =>
      Probability.eventProb (fun x : F =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode e) (psi e)
          (a.active (Sum.inl ())) (Gamma e) (a.active (Sum.inr e)) x)) := by
  rw [curveExtensionGlobalSystem_satFrac_eq_eventProb
    S H Y psi activeNode Gamma hsourceWindow hwindow a]
  rw [Probability.eventProb_prod_eq_avg_right]

/-- The source assignment read off a target assignment: its active LDF is the old LDF
`a.active (Sum.inl ())`. -/
def curveExtensionGlobalSystem_sourceAssignment
    {d sOld rOld m k sNew rNew : ℕ} (S : Finset F) (H : Finset F)
    (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew)
    (a : (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).Assignment) :
    (curveExtensionSourceSystem psi activePoint hsourceWindow).Assignment :=
  { active := fun _ => a.active (Sum.inl ())
    core := fun _ => 0 }

/-! ### Completeness -/

/-- Completeness of the global curve extension: if an LDF `g` of degree `rOld` satisfies
every old equation and the curves `Gamma e` interpolate the active points, then extending
`g` along each curve (`curveExtensionLDF`) gives a target assignment of satisfied
fraction `1`. -/
theorem curveExtensionGlobalSystem_complete
    {d sOld rOld m k sNew rNew D : ℕ} (S : Finset F) (hS : S.Nonempty)
    (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (g : LDF F d rOld)
    (hGamma : ∀ (e : OldEq) (i : Fin d), (Gamma e i).totalDegree ≤ D)
    (hdegree : rOld * D ≤ S.card - 1)
    (hGammaNode : ∀ (e : OldEq) (j : Fin m) (i : Fin d),
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode e j : F)) (Gamma e i) =
        activePoint e j i)
    (hsource : ∀ e : OldEq,
      MvPolynomial.eval (fun j => g.eval (activePoint e j)) (psi e) = 0)
    (hsourceWindow : sOld ≤ rOld)
    (hwindow : sNew ≤ rNew) (hgrid : k * (H.card - 1) ≤ sNew) :
    ∃ a : (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).Assignment, a.satFrac = 1 := by
  classical
  let f : OldEq → LDF F k rNew := fun e =>
    (curveExtensionLDF H Y g (Gamma e)).ofLE (hgrid.trans hwindow)
  let a : (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).Assignment :=
    { active := fun i =>
        match i with
        | Sum.inl _ => g
        | Sum.inr e => f e
      core := fun _ => 0 }
  refine ⟨a, ?_⟩
  rw [curveExtensionGlobalSystem_satFrac_eq_eventProb
    S H Y psi activeNode Gamma hsourceWindow hwindow a]
  have hall : ∀ p : OldEq × F,
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
        (a.active (Sum.inl ())) (Gamma p.1) (a.active (Sum.inr p.1)) p.2 := by
    rintro ⟨e, x⟩
    have h := curveExtension_extension hS H Y g (Gamma e) (hGamma e)
      hdegree (activeNode e) (activePoint e) (hGammaNode e) (psi e)
      (hsource e) hwindow hgrid x
    change curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode e) (psi e) g (Gamma e)
      ((curveExtensionLDF H Y g (Gamma e)).ofLE (hgrid.trans hwindow)) x
    exact h
  have hevent :
      (fun p : OldEq × F =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
          (a.active (Sum.inl ())) (Gamma p.1) (a.active (Sum.inr p.1)) p.2) =
      (fun _ => True) := by
    funext p
    exact propext ⟨fun _ => True.intro, fun _ => hall p⟩
  rw [hevent]
  have hindicator : Probability.propIndicator (True : Prop) = (1 : ℝ) := by
    simp [Probability.propIndicator]
  exact (Probability.eventProb_const (Ω := OldEq × F) True).trans hindicator

/-! ### Restriction -/

/-- Restriction for the global curve extension: let `R` bound both the interpolation
degree `S.card - 1` and the composed degree `rOld * D`, with `R / |F| < eta`.  If a target
assignment accepts with probability above `gamma`, then its old LDF satisfies the source
system with probability above `gamma - eta`. -/
theorem curveExtensionGlobalSystem_restriction
    {d sOld rOld m k sNew rNew D R : ℕ} (S : Finset F)
    (H : Finset F) (Y : S ↪ (Fin k → H))
    (psi : OldEq → MvPolynomial (Fin m) F)
    (activeNode : OldEq → Fin m → S)
    (activePoint : OldEq → Fin m → (Fin d → F))
    (Gamma : OldEq → Fin d → MvPolynomial (Fin 1) F)
    (hGamma : ∀ (e : OldEq) (i : Fin d), (Gamma e i).totalDegree ≤ D)
    (hGammaNode : ∀ (e : OldEq) (j : Fin m) (i : Fin d),
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode e j : F)) (Gamma e i) =
        activePoint e j i)
    (hinterpolation : S.card - 1 ≤ R)
    (hcomposition : rOld * D ≤ R)
    (hsourceWindow : sOld ≤ rOld) (hwindow : sNew ≤ rNew)
    {eta gamma : ℝ} (heta : 0 < eta)
    (hthreshold : (R : ℝ) / (Fintype.card F : ℝ) < eta)
    (a : (curveExtensionGlobalSystem S H Y psi activeNode Gamma
      hsourceWindow hwindow).Assignment)
    (hacc : gamma < a.satFrac) :
    gamma - eta <
      (curveExtensionGlobalSystem_sourceAssignment S H Y psi activeNode activePoint
        Gamma hsourceWindow hwindow a).satFrac := by
  let old : LDF F d rOld := a.active (Sum.inl ())
  let new : OldEq → LDF F k rNew := fun e => a.active (Sum.inr e)
  let Sat : OldEq → F → Prop := fun e x =>
    curveExtensionConjunctionSatisfied
      (curveExtensionFieldEmbedding Y) (activeNode e) (psi e) old (Gamma e)
      (new e) x
  have hacc' : gamma < Probability.eventProb (fun p : OldEq × F => Sat p.1 p.2) := by
    change gamma < Probability.eventProb (fun p : OldEq × F =>
      curveExtensionConjunctionSatisfied
        (curveExtensionFieldEmbedding Y) (activeNode p.1) (psi p.1)
        (a.active (Sum.inl ())) (Gamma p.1) (a.active (Sum.inr p.1)) p.2)
    have hacc0 := hacc
    rw [curveExtensionGlobalSystem_satFrac_eq_eventProb
      S H Y psi activeNode Gamma hsourceWindow hwindow a] at hacc0
    exact hacc0
  have hpotential : gamma - eta < Probability.eventProb
      (fun e : OldEq => eta < Probability.eventProb (fun x : F => Sat e x)) :=
    claim34_potential_fraction_gt_of_global_acceptance Sat heta.le hacc'
  have hsource : ∀ e : OldEq,
      eta < Probability.eventProb (fun x : F => Sat e x) →
        MvPolynomial.eval (fun j => old.eval (activePoint e j)) (psi e) = 0 := by
    intro e he
    have hconj : eta ≤ Probability.eventProb (fun x : F =>
        curveExtensionConjunctionSatisfied
          (curveExtensionFieldEmbedding Y) (activeNode e) (psi e) old
          (Gamma e) (new e) x) := by
      simpa [Sat] using (le_of_lt he)
    exact curveExtension_restriction (S := S) (d := d) (r := rOld) (D := D)
      (k := k) (rNew := rNew) (R := R) (m := m) (curveExtensionFieldEmbedding Y)
      old (Gamma e) (hGamma e)
      (activeNode e) (activePoint e) (hGammaNode e) (psi e) (new e)
      hinterpolation hcomposition heta hthreshold hconj
  have hsourceEvent :
      Probability.eventProb (fun e : OldEq =>
        eta < Probability.eventProb (fun x : F => Sat e x)) ≤
      Probability.eventProb (fun e : OldEq =>
        MvPolynomial.eval (fun j => old.eval (activePoint e j)) (psi e) = 0) := by
    apply Probability.eventProb_mono
    intro e he
    exact hsource e he
  have hfinal : gamma - eta < Probability.eventProb (fun e : OldEq =>
      MvPolynomial.eval (fun j => old.eval (activePoint e j)) (psi e) = 0) :=
    lt_of_lt_of_le hpotential hsourceEvent
  rw [curveExtensionSourceSystem_satFrac_eq_eventProb
    psi activePoint hsourceWindow
    (curveExtensionGlobalSystem_sourceAssignment S H Y psi activeNode activePoint
      Gamma hsourceWindow hwindow a)]
  change gamma - eta < Probability.eventProb (fun e : OldEq =>
    MvPolynomial.eval
      (fun j => (a.active (Sum.inl ())).eval (activePoint e j)) (psi e) = 0)
  exact hfinal

end Global

end
end
end PCP.DFKRS
