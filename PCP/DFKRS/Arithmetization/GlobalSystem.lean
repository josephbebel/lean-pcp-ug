import PCP.DFKRS.Arithmetization.Restriction
import PCP.DFKRS.MainReduction
import Probability.Events.Zero

/-!
# DFKRS §5.7: the global arithmetization system

The one-equation arithmetization system (`sumcheckArithmetizationSystem`) records the
old-domain values in the core. For a whole system of equations this is not enough: the old
low-degree function (LDF) is shared by all equations, and the restriction argument must
recover one and the same old assignment. The global system therefore keeps the old LDF as an
active component and adds one sum-check LDF for each old equation. The target equation
indexed by `(e, x)` is the complete root/path/leaf conjunction for `e` at the leaf point `x`.

The source and target acceptance probabilities are the two events of the paper,

```
avg e, [sum_y kappa_e(y) E[y] = rhs_e]
avg (e,x), [all sum-check equations for e at x]
```

with the coefficient sum kept unexpanded and the conjunction kept as one event rather than
split into individual equations. The main results are completeness
(`sumcheckGlobalSystem_complete`) and restriction (`sumcheckGlobalSystem_restriction`).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Global

variable {OldEq : Type} [Fintype OldEq] [Nonempty OldEq]

/-! ### Source and target systems -/

/-- The source system: for each old equation `e`, the condensed active expression
`∑ y, κ_e(y) · E(y) - rhs_e` of DFKRS §5.7, with `rhs_e` read from the core. The parameter `n`
is one less than the number of condensed coordinates, matching the indexing of
`sumcheckCandidateStages_agreement`. -/
def sumcheckSourceSystem {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hwindow : s ≤ r) : RestrictedEqSystem F where
  ActIdx := Unit
  activeDomain := fun _ => sumcheckDomain (F := F) (n + 1) s r hwindow
  CoreIdx := OldEq
  EqIdx := OldEq
  evalEq := fun e active core =>
    (        ∑ y : Fin (n + 1) → H, kappa e y *
          (active ()).eval (DHK.ReedMuller.LDE.GridPoint.val y)) -
      core e
  activeDep := fun _ => 1
  coreDep := fun _ => 1

/-- The conjunction event of the target system for old equation `e` at leaf point `x`: all
sum-check equations for `e` hold, with the root target `rhs e` and the leaf values read from
the old LDF `old`. The old LDF is an argument rather than core data, so all old equations
see the same source assignment. -/
def sumcheckGlobalConjunctionSatisfied {n r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (old : LDF F (n + 1) r)
    (new : OldEq → LDF F ((n + 1) + 1) r)
    (rhs : OldEq → F) (e : OldEq) (x : Fin (n + 1) → F) : Prop :=
  sumcheckConjunctionSatisfied H (kappa e) nodes hd (new e)
    (fun c =>
      match c with
      | Sum.inl _ => rhs e
      | Sum.inr y => old.eval y) x

/-- The global target system. It keeps the source LDF as one active component and has one new
sum-check LDF per old equation; the equation indexed by `(e, x)` is the `0`/`1` indicator of
the failure of the conjunction `sumcheckGlobalConjunctionSatisfied` for `e` at `x`. -/
noncomputable def sumcheckGlobalSystem {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    RestrictedEqSystem F := by
  classical
  exact
    { ActIdx := Unit ⊕ OldEq
      activeDomain := fun i =>
        match i with
        | Sum.inl _ => sumcheckDomain (F := F) (n + 1) s r hsourceWindow
        | Sum.inr _ => sumcheckDomain (F := F) ((n + 1) + 1)
            (2 * (n + 1) * s) r hwindow
      CoreIdx := OldEq
      EqIdx := OldEq × (Fin (n + 1) → F)
      evalEq := fun p active core =>
        if sumcheckGlobalConjunctionSatisfied H kappa nodes hd
            (active (Sum.inl ())) (fun e => active (Sum.inr e)) core p.1 p.2 then
          0
        else
          1
      activeDep := fun _ => 2
      coreDep := fun _ => 1 }

instance sumcheckSourceSystem_eqIdxFintype {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hwindow : s ≤ r) :
    Fintype (sumcheckSourceSystem H kappa hwindow).EqIdx := by
  dsimp [sumcheckSourceSystem]
  infer_instance

instance sumcheckSourceSystem_eqIdxNonempty {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hwindow : s ≤ r) :
    Nonempty (sumcheckSourceSystem H kappa hwindow).EqIdx := by
  dsimp [sumcheckSourceSystem]
  infer_instance

instance sumcheckGlobalSystem_eqIdxFintype {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    Fintype (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).EqIdx := by
  dsimp [sumcheckGlobalSystem]
  infer_instance

instance sumcheckGlobalSystem_eqIdxNonempty {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) :
    Nonempty (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).EqIdx := by
  dsimp [sumcheckGlobalSystem]
  infer_instance

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sumcheckSourceSystem_activeDep {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hwindow : s ≤ r) (e) :
    (sumcheckSourceSystem H kappa hwindow).activeDep e = 1 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sumcheckSourceSystem_coreDep {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hwindow : s ≤ r) (e) :
    (sumcheckSourceSystem H kappa hwindow).coreDep e = 1 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sumcheckGlobalSystem_activeDep {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) (e) :
    (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).activeDep e = 2 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sumcheckGlobalSystem_coreDep {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r) (e) :
    (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).coreDep e = 1 := by
  rfl

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sumcheckSourceSystem_evalEq_eq_zero_iff {n s r : ℕ}
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hwindow : s ≤ r) (e : OldEq)
    (a : (sumcheckSourceSystem H kappa hwindow).Assignment) :
    (sumcheckSourceSystem H kappa hwindow).evalEq e a.active a.core = 0 ↔
      (∑ y : Fin (n + 1) → H, kappa e y *
        (a.active ()).eval (DHK.ReedMuller.LDE.GridPoint.val y)) = a.core e := by
  change (_ - a.core e = 0) ↔ _
  exact sub_eq_zero

omit [Fintype OldEq] [Nonempty OldEq] in
@[simp] theorem sumcheckGlobalSystem_evalEq_eq_zero_iff {n s r : ℕ}
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (p : OldEq × (Fin (n + 1) → F))
    (a : (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).Assignment) :
    (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).evalEq
        p a.active a.core = 0 ↔
      sumcheckGlobalConjunctionSatisfied H kappa nodes hd
        (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2 := by
  classical
  change (if sumcheckGlobalConjunctionSatisfied H kappa nodes hd
      (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2 then
      (0 : F) else 1) = 0 ↔ _
  by_cases hp : sumcheckGlobalConjunctionSatisfied H kappa nodes hd
      (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2
  · simp [hp]
  · simp [hp]

/-! ### Satisfaction fractions as event probabilities -/

theorem sumcheckSourceSystem_satFrac_eq_eventProb {n s r : ℕ}
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (hwindow : s ≤ r)
    (a : (sumcheckSourceSystem H kappa hwindow).Assignment) :
    a.satFrac = Probability.eventProb
      (fun e : OldEq =>
        (∑ y : Fin (n + 1) → H, kappa e y *
          (a.active ()).eval (DHK.ReedMuller.LDE.GridPoint.val y)) = a.core e) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (sumcheckSourceSystem H kappa hwindow).EqIdx =
      Fintype.card OldEq := rfl
  have hne : Fintype.card
      (sumcheckSourceSystem H kappa hwindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro e _
  exact sumcheckSourceSystem_evalEq_eq_zero_iff
    H kappa hwindow e a

theorem sumcheckGlobalSystem_satFrac_eq_eventProb {n s r : ℕ}
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (a : (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).Assignment) :
    a.satFrac = Probability.eventProb
      (fun p : OldEq × (Fin (n + 1) → F) =>
        sumcheckGlobalConjunctionSatisfied H kappa nodes hd
          (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2) := by
  classical
  unfold RestrictedEqSystem.Assignment.satFrac
  have hcardEq : Fintype.card
      (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).EqIdx =
      Fintype.card (OldEq × (Fin (n + 1) → F)) := rfl
  have hne : Fintype.card
      (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).EqIdx ≠ 0 :=
    Fintype.card_ne_zero
  rw [dite_eq_right hne]
  rw [DHK.eventProb_eq_card_filter_div]
  rw [hcardEq]
  congr 1
  apply congrArg Nat.cast
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro p _
  exact sumcheckGlobalSystem_evalEq_eq_zero_iff
    H kappa nodes hd hsourceWindow hwindow p a

theorem sumcheckGlobalSystem_satFrac_eq_fiberAvg {n s r : ℕ}
    (H : Finset F) (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (a : (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).Assignment) :
    a.satFrac = Probability.avg (fun e : OldEq =>
      Probability.eventProb (fun x : Fin (n + 1) → F =>
        sumcheckGlobalConjunctionSatisfied H kappa nodes hd
          (a.active (Sum.inl ())) (fun e' => a.active (Sum.inr e')) a.core e x)) := by
  rw [sumcheckGlobalSystem_satFrac_eq_eventProb
    H kappa nodes hd hsourceWindow hwindow a]
  rw [Probability.eventProb_prod_eq_avg_right]

/-! ### The old assignment carried into the source -/

/-- The source-system assignment read off a global assignment: its old LDF and its core. -/
def sumcheckGlobalSystem_sourceAssignment {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hd : 0 < n + 1)
    (hsourceWindow : s ≤ r) (hwindow : 2 * (n + 1) * s ≤ r)
    (a : (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).Assignment) :
    (sumcheckSourceSystem H kappa hsourceWindow).Assignment :=
  { active := fun _ => a.active (Sum.inl ())
    core := a.core }

/-- An explicit honest witness for the one-equation system: the product-terminal stage LDF,
with root target `target` and leaf values `E`, satisfies every equation. Unlike the
existential `sumcheckArithmetizationSystem_complete`, this names the core, which the global
completeness theorem needs because the old LDF stays active instead of being copied into a
new core assignment. -/
theorem sumcheckArithmetizationSystem_explicit_complete
    {n s r : ℕ} (H : Finset F)
    (kappa : (Fin (n + 1) → H) → F) (nodes : Fin (n + 1) → F)
    (hnodes : Function.Injective nodes) (hd : 0 < n + 1)
    (hwindow : 2 * (n + 1) * s ≤ r)
    (E : LDF F (n + 1) s)
    (chain : DHK.Sumcheck.PolynomialHonestChain H (n + 1)
      (sumcheckProductTerminalPolynomial H kappa E))
    (target : F)
    (htarget : target =
      ∑ y : Fin (n + 1) → H, kappa y * E.eval
        (DHK.ReedMuller.LDE.GridPoint.val y))
    (hfit : (n + 1) * (H.card - 1) + s + ((n + 1) - 1) ≤ r) :
    ∀ q : SumcheckEquationTag (n + 1) × (Fin (n + 1) → F),
      (sumcheckArithmetizationSystem H kappa nodes hd hwindow).evalEq q
          (fun _ =>
            (sumcheckProductStageLDF H kappa E chain nodes hnodes).ofLE hfit)
          (fun c =>
            match c with
            | Sum.inl _ => target
            | Sum.inr x => E.eval x) = 0 := by
  let f₀ := sumcheckProductStageLDF H kappa E chain nodes hnodes
  let f := f₀.ofLE hfit
  let core : SumcheckCore (F := F) (n + 1) → F :=
    fun c =>
      match c with
      | Sum.inl _ => target
      | Sum.inr x => E.eval x
  intro e
  rcases e with ⟨tag, x⟩
  cases tag with
  | root =>
      change
        ((∑ z : H,
          f.eval (sumcheckStageNode nodes ⟨0, hd⟩
            (sumcheckZeroTail (by omega)
              (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)))) -
            core (Sum.inl ())) = 0)
      have hroot :
          (∑ z : H, f.eval (sumcheckStageNode nodes ⟨0, hd⟩
            (sumcheckZeroTail (by omega)
              (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))))) = target := by
        calc
          _ = ∑ z : H, f₀.eval (sumcheckStageNode nodes ⟨0, hd⟩
              (sumcheckZeroTail (by omega)
                (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)))) := by
            simp [f]
          _ = ∑ z : H,
              (sumcheckProductPartialLDF H kappa E chain 1).eval
                (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) := by
            apply Finset.sum_congr rfl
            intro z _hz
            exact sumcheckProductStageLDF_eval_zeroTail H kappa E chain nodes hnodes
              ⟨0, hd⟩ (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))
          _ = ∑ y : Fin (n + 1) → H, kappa y * E.eval
              (DHK.ReedMuller.LDE.GridPoint.val y) :=
            sumcheckProductPartialLDF_root H kappa E chain hd
          _ = target := htarget.symm
      rw [hroot]
      simp [core]
  | path k =>
      let u : Fin (k.val + 1) → F :=
        fun i => x (Fin.castLE (by omega) i)
      change f.eval (sumcheckStageNode nodes (sumcheckPathStage k)
          (sumcheckZeroTail (by omega) u)) -
          ∑ z : H, f.eval (sumcheckStageNode nodes (sumcheckPathNext k)
            (sumcheckZeroTail (by omega) (Fin.snoc u (z : F)))) = 0
      have hleft :
          f.eval (sumcheckStageNode nodes (sumcheckPathStage k)
            (sumcheckZeroTail (by omega) u)) =
            (sumcheckProductPartialLDF H kappa E chain (k.val + 1)).eval u := by
        simp [f]
        exact sumcheckProductStageLDF_eval_zeroTail H kappa E chain nodes hnodes
          (sumcheckPathStage k) u
      have hright :
          (∑ z : H, f.eval (sumcheckStageNode nodes (sumcheckPathNext k)
            (sumcheckZeroTail (by omega) (Fin.snoc u (z : F))))) =
            ∑ z : H, (sumcheckProductPartialLDF H kappa E chain
              (k.val + 1 + 1)).eval (Fin.snoc u (z : F)) := by
        apply Finset.sum_congr rfl
        intro z _hz
        simp [f]
        exact sumcheckProductStageLDF_eval_zeroTail H kappa E chain nodes hnodes
          (sumcheckPathNext k) (Fin.snoc u (z : F))
      have hchain :
          (sumcheckProductPartialLDF H kappa E chain (k.val + 1)).eval u =
            ∑ z : H, (sumcheckProductPartialLDF H kappa E chain
              (k.val + 1 + 1)).eval (Fin.snoc u (z : F)) :=
        sumcheckProductPartialLDF_path H kappa E chain (k := k.val)
          (by omega) u
      rw [hleft, hright, hchain]
      ring
  | leaf =>
      change f.eval (sumcheckStageNode nodes (sumcheckLeafStage hd) x) -
          (sumcheckKappaLDF H kappa).eval x * core (Sum.inr x) = 0
      have hleaf :
          f.eval (sumcheckStageNode nodes (sumcheckLeafStage hd) x) =
            (sumcheckKappaLDF H kappa).eval x * E.eval x := by
        simp [f, sumcheckLeafStage]
        exact sumcheckProductStageLDF_eval_leaf H kappa E chain nodes hnodes hd x
      rw [hleaf]
      simp [core]

/-! ### The root-recovery paper step -/

/-- Root recovery: if the core agrees with `E` and the sum-check conjunction holds with
probability `delta` above the threshold `max R D / |F|`, where `D = (n+1)(|H|-1) + r`, then the
claimed root value equals the condensed sum `∑ y, κ(y) · E(y)`. -/
theorem sumcheckGlobal_root_recovery {n r R : ℕ} (H : Finset F)
    (kappa : (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F)
    (hd : 0 < n + 1) (E : LDF F (n + 1) r)
    (f : LDF F ((n + 1) + 1) R)
    (core : SumcheckCore (F := F) (n + 1) → F)
    (chain : DHK.Sumcheck.PolynomialHonestChain H (n + 1)
      (sumcheckProductTerminalPolynomial H kappa E))
    (hcore : ∀ x : Fin (n + 1) → F, core (Sum.inr x) = E.eval x)
    {delta : ℝ}
    (hdelta : 0 < delta)
    (hthreshold :
      ((max R ((n + 1) * (H.card - 1) + r) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) < delta)
    (hconj : delta ≤ Probability.eventProb (fun x : Fin (n + 1) → F =>
      sumcheckConjunctionSatisfied H kappa nodes hd f core x)) :
    (∑ y : Fin (n + 1) → H, kappa y * E.eval
      (DHK.ReedMuller.LDE.GridPoint.val y)) = core (Sum.inl ()) := by
  have hstage := sumcheckCandidateStages_agreement H kappa f core E chain
    nodes hd hcore delta hthreshold hconj
  have hpositive : 0 < Probability.eventProb (fun x : Fin (n + 1) → F =>
      sumcheckConjunctionSatisfied H kappa nodes hd f core x) :=
    lt_of_lt_of_le hdelta hconj
  have hex : ∃ x : Fin (n + 1) → F,
      sumcheckConjunctionSatisfied H kappa nodes hd f core x := by
    by_contra h
    push Not at h
    have hzero := (Probability.eventProb_eq_zero_iff_forall_not
      (fun x : Fin (n + 1) → F =>
        sumcheckConjunctionSatisfied H kappa nodes hd f core x)).2 h
    linarith
  obtain ⟨x, hx⟩ := hex
  have hroot := hx SumcheckEquationTag.root
  change
    ((∑ z : H, f.eval (sumcheckStageNode nodes ⟨0, hd⟩
      (sumcheckZeroTail (by omega)
        (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))))) -
      core (Sum.inl ())) = 0 at hroot
  have hsum :
      (∑ z : H, f.eval (sumcheckStageNode nodes ⟨0, hd⟩
        (sumcheckZeroTail (by omega)
          (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))))) =
      ∑ z : H, (sumcheckProductPartialLDF H kappa E chain 1).eval
        (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) := by
    apply Finset.sum_congr rfl
    intro z _hz
    have hc := sumcheckCandidatePartialLDF_eval f nodes
      (⟨0, hd⟩ : Fin (n + 1))
      (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))
    have hs := hstage (⟨0, hd⟩ : Fin (n + 1))
      (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))
    calc
      f.eval (sumcheckStageNode nodes ⟨0, hd⟩
          (sumcheckZeroTail (by omega)
            (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)))) =
          (sumcheckCandidatePartialLDF f nodes ⟨0, hd⟩).eval
            (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) := by
        simpa using hc.symm
      _ = (sumcheckProductPartialLDF H kappa E chain 1).eval
          (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) := by
        simpa using hs
  have hroot' :
      (∑ z : H, f.eval (sumcheckStageNode nodes ⟨0, hd⟩
        (sumcheckZeroTail (by omega)
          (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))))) = core (Sum.inl ()) :=
    sub_eq_zero.mp hroot
  calc
    (∑ y : Fin (n + 1) → H, kappa y * E.eval
        (DHK.ReedMuller.LDE.GridPoint.val y)) =
      ∑ z : H, (sumcheckProductPartialLDF H kappa E chain 1).eval
        (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) :=
      (sumcheckProductPartialLDF_root H kappa E chain hd).symm
    _ = ∑ z : H, f.eval (sumcheckStageNode nodes ⟨0, hd⟩
        (sumcheckZeroTail (by omega)
        (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)))) := hsum.symm
    _ = core (Sum.inl ()) := hroot'

/-! ### Global completeness -/

/-- **Completeness of the global system (DFKRS §5.7).** If `E` satisfies every old equation,
`rhs e = ∑ y, κ_e(y) · E(y)`, and the degree bound `hfit` holds, some assignment of the global
system satisfies all of its equations. -/
theorem sumcheckGlobalSystem_complete {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F) (hnodes : Function.Injective nodes)
    (hd : 0 < n + 1) (hsourceWindow : s ≤ r)
    (hwindow : 2 * (n + 1) * s ≤ r)
    (E : LDF F (n + 1) s) (rhs : OldEq → F)
    (hEq : ∀ e : OldEq, rhs e =
      ∑ y : Fin (n + 1) → H, kappa e y * E.eval
        (DHK.ReedMuller.LDE.GridPoint.val y))
    (hfit : (n + 1) * (H.card - 1) + s + ((n + 1) - 1) ≤ r) :
    ∃ a : (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).Assignment,
      a.satFrac = 1 := by
  classical
  let f : OldEq → LDF F ((n + 1) + 1) r := fun e =>
    (sumcheckProductStageLDF H (kappa e) E
      (sumcheckProductPolynomialChain H (kappa e) E) nodes hnodes).ofLE hfit
  let a : (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).Assignment :=
    { active := fun i =>
        match i with
        | Sum.inl _ => E.ofLE hsourceWindow
        | Sum.inr e => f e
      core := rhs }
  refine ⟨a, ?_⟩
  rw [sumcheckGlobalSystem_satFrac_eq_eventProb
    H kappa nodes hd hsourceWindow hwindow a]
  have hall : ∀ p : OldEq × (Fin (n + 1) → F),
      sumcheckGlobalConjunctionSatisfied H kappa nodes hd
        (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2 := by
    rintro ⟨e, x⟩
    change ∀ tag, sumcheckEquationValue H (kappa e) nodes hd tag x (f e)
      (fun c =>
        match c with
        | Sum.inl _ => rhs e
        | Sum.inr y => E.eval y) = 0
    intro tag
    have hq := sumcheckArithmetizationSystem_explicit_complete
      H (kappa e) nodes hnodes hd hwindow E
      (sumcheckProductPolynomialChain H (kappa e) E) (rhs e) (hEq e) hfit
      (tag, x)
    change sumcheckEquationValue H (kappa e) nodes hd tag x (f e)
      (fun c =>
        match c with
        | Sum.inl _ => rhs e
        | Sum.inr y => E.eval y) = 0 at hq
    simpa [f] using hq
  have hevent :
      (fun p : OldEq × (Fin (n + 1) → F) =>
        sumcheckGlobalConjunctionSatisfied H kappa nodes hd
          (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2) =
      (fun _ => True) := by
    funext p
    exact propext ⟨fun _ => True.intro, fun _ => hall p⟩
  rw [hevent]
  have hindicator : Probability.propIndicator (True : Prop) = (1 : ℝ) := by
    simp [Probability.propIndicator]
  exact (Probability.eventProb_const
    (Ω := OldEq × (Fin (n + 1) → F)) True).trans hindicator

/-! ### Global restriction -/

/-- **Restriction for the global system (DFKRS §5.7).** If a global assignment satisfies more
than a `gamma` fraction of the target equations and `max r D / |F| < eta`, where
`D = (n+1)(|H|-1) + r`, then its source assignment satisfies more than a `gamma - eta` fraction
of the old equations. -/
theorem sumcheckGlobalSystem_restriction {n s r : ℕ} (H : Finset F)
    (kappa : OldEq → (Fin (n + 1) → H) → F)
    (nodes : Fin (n + 1) → F)
    (hd : 0 < n + 1) (hsourceWindow : s ≤ r)
    (hwindow : 2 * (n + 1) * s ≤ r)
    {eta gamma : ℝ} (heta : 0 < eta)
    (hthreshold :
      ((max r ((n + 1) * (H.card - 1) + r) : ℕ) : ℝ) /
        (Fintype.card F : ℝ) < eta)
    (a : (sumcheckGlobalSystem H kappa nodes hd hsourceWindow hwindow).Assignment)
    (hacc : gamma < a.satFrac) :
    gamma - eta <
      (sumcheckGlobalSystem_sourceAssignment H kappa nodes hd
        hsourceWindow hwindow a).satFrac := by
  let old : LDF F (n + 1) r := a.active (Sum.inl ())
  let new : OldEq → LDF F ((n + 1) + 1) r :=
    fun e => a.active (Sum.inr e)
  let Sat : OldEq → (Fin (n + 1) → F) → Prop := fun e x =>
    sumcheckGlobalConjunctionSatisfied H kappa nodes hd old new a.core e x
  have hacc' : gamma < Probability.eventProb
      (fun p : OldEq × (Fin (n + 1) → F) => Sat p.1 p.2) := by
    change gamma < Probability.eventProb
      (fun p : OldEq × (Fin (n + 1) → F) =>
        sumcheckGlobalConjunctionSatisfied H kappa nodes hd
          (a.active (Sum.inl ())) (fun e => a.active (Sum.inr e)) a.core p.1 p.2)
    have hacc0 := hacc
    rw [sumcheckGlobalSystem_satFrac_eq_eventProb
      H kappa nodes hd hsourceWindow hwindow a] at hacc0
    exact hacc0
  have hpotential : gamma - eta < Probability.eventProb
      (fun e : OldEq => eta < Probability.eventProb (fun x => Sat e x)) :=
    claim34_potential_fraction_gt_of_global_acceptance Sat heta.le hacc'
  have hsource : ∀ e : OldEq,
      eta < Probability.eventProb (fun x => Sat e x) →
        (∑ y : Fin (n + 1) → H, kappa e y * old.eval
          (DHK.ReedMuller.LDE.GridPoint.val y)) = a.core e := by
    intro e he
    let core : SumcheckCore (F := F) (n + 1) → F := fun c =>
      match c with
      | Sum.inl _ => a.core e
      | Sum.inr x => old.eval x
    have hcore : ∀ x : Fin (n + 1) → F, core (Sum.inr x) = old.eval x := by
      intro x
      rfl
    have hconj : eta ≤ Probability.eventProb
        (fun x : Fin (n + 1) → F =>
          sumcheckConjunctionSatisfied H (kappa e) nodes hd (new e) core x) := by
      simpa [Sat, sumcheckGlobalConjunctionSatisfied, core] using (le_of_lt he)
    have hroot := sumcheckGlobal_root_recovery H (kappa e) nodes hd
      old (new e) core (sumcheckProductPolynomialChain H (kappa e) old)
      hcore heta hthreshold hconj
    simpa [core] using hroot
  have hsourceEvent :
      Probability.eventProb (fun e : OldEq =>
        eta < Probability.eventProb (fun x : Fin (n + 1) → F => Sat e x)) ≤
      Probability.eventProb (fun e : OldEq =>
        (∑ y : Fin (n + 1) → H, kappa e y * old.eval
          (DHK.ReedMuller.LDE.GridPoint.val y)) = a.core e) := by
    apply Probability.eventProb_mono
    intro e he
    exact hsource e he
  have hfinal : gamma - eta < Probability.eventProb (fun e : OldEq =>
      (∑ y : Fin (n + 1) → H, kappa e y * old.eval
        (DHK.ReedMuller.LDE.GridPoint.val y)) = a.core e) :=
    lt_of_lt_of_le hpotential hsourceEvent
  rw [sumcheckSourceSystem_satFrac_eq_eventProb
    H kappa hsourceWindow
    (sumcheckGlobalSystem_sourceAssignment H kappa nodes hd
      hsourceWindow hwindow a)]
  change gamma - eta < Probability.eventProb (fun e : OldEq =>
    (∑ y : Fin (n + 1) → H, kappa e y *
      (a.active (Sum.inl ())).eval (DHK.ReedMuller.LDE.GridPoint.val y)) = a.core e)
  exact hfinal

end Global

end
end
end PCP.DFKRS
