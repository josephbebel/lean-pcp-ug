import PCP.DFKRS.Arithmetization.StageCoordinateProduct

/-!
# The arithmetization equation family for DFKRS Lemma 5.7

For one condensed equation, the arithmetization step of Dinur–Fischer–Kindler–Raz–Safra
(DFKRS) keeps the old-domain point values in the core and makes the sum-check low-degree
function (LDF) its only active domain. This file defines the root, path and leaf residuals
of DFKRS (5.15), collects them as a `RestrictedEqSystem`, and proves the completeness half
of Lemma 5.7: an honest assignment satisfies every equation. The restriction (soundness)
estimate is in `PCP.DFKRS.Arithmetization.Restriction`.
-/

namespace PCP.DFKRS
section

noncomputable section

open scoped BigOperators

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### Tags, core values, and the generated active domain -/

/-- One equation in a sum-check conjunction. -/
inductive SumcheckEquationTag (d : ℕ) where
  | root
  | path (k : Fin (d - 1))
  | leaf
deriving DecidableEq, Fintype

/-- The root claim and the old-domain point values used by the leaf equations.
The universe-`0` field convention matches the concrete finite-field systems in
the rest of the component; it also keeps this index available to `RestrictedEqSystem`.
-/
abbrev SumcheckCore (d : ℕ) := Unit ⊕ (Fin d → F)

/-- The new domain in the arithmetization step: dimension `d`, lower degree `s` and upper
degree `r`. The system below uses it with dimension `d + 1`, the paper's lower degree bound
`2*d*s`, and the upper degree `r` of the old active domain. -/
def sumcheckDomain (d s r : ℕ) (hwindow : s ≤ r) : Domain F where
  dim := d
  lowerDeg := s
  upperDeg := r
  param := Finset.univ
  lower_le_upper := hwindow
  param_nonempty := by
    exact Finset.univ_nonempty

/-- The stage index `k` of the path equation number `k`. -/
def sumcheckPathStage {d : ℕ} (k : Fin (d - 1)) : Fin d :=
  ⟨k.val, by omega⟩

/-- The stage index `k + 1` that the path equation number `k` sums over. -/
def sumcheckPathNext {d : ℕ} (k : Fin (d - 1)) : Fin d :=
  ⟨k.val + 1, by omega⟩

/-- The last stage index `d - 1`, read by the leaf equations. -/
def sumcheckLeafStage {d : ℕ} (hd : 0 < d) : Fin d :=
  ⟨d - 1, by omega⟩

/-! ### The exact root/path/leaf residuals -/

/-- The value of one DFKRS (5.15) equation at a candidate sum-check LDF. -/
def sumcheckEquationValue {d r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (a : Fin d → F) (hd : 0 < d)
    (tag : SumcheckEquationTag d) (x : Fin d → F)
    (f : LDF F (d + 1) r) (core : SumcheckCore (F := F) d → F) : F :=
  match tag with
  | .root =>
      (∑ z : H, f.eval
        (sumcheckStageNode a ⟨0, hd⟩
          (sumcheckZeroTail (by omega)
            (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))))) -
        core (Sum.inl ())
  | .path k =>
      let u : Fin (k.val + 1) → F :=
        fun i => x (Fin.castLE (by omega) i)
      f.eval
          (sumcheckStageNode a (sumcheckPathStage k)
            (sumcheckZeroTail (by omega) u)) -
        ∑ z : H, f.eval
          (sumcheckStageNode a (sumcheckPathNext k)
            (sumcheckZeroTail (by omega) (Fin.snoc u (z : F))))
  | .leaf =>
      f.eval (sumcheckStageNode a (sumcheckLeafStage hd) x) -
        (sumcheckKappaLDF H κ).eval x * core (Sum.inr x)

/-- The concrete arithmetization system for one condensed equation.  The active
assignment is the new sum-check LDF; the root target and old-domain values are
the only core data read by the equations. -/
def sumcheckArithmetizationSystem {d s r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (a : Fin d → F) (hd : 0 < d)
    (hwindow : 2 * d * s ≤ r) : RestrictedEqSystem F where
  ActIdx := Unit
  activeDomain := fun _ =>
    sumcheckDomain (F := F) (d + 1) (2 * d * s) r hwindow
  CoreIdx := SumcheckCore (F := F) d
  EqIdx := SumcheckEquationTag d × (Fin d → F)
  evalEq := fun e active core =>
    sumcheckEquationValue H κ a hd e.1 e.2 (active ()) core
  activeDep := fun _ => 1
  coreDep := fun e =>
    match e.1 with
    | .root => 1
    | .path _ => 0
    | .leaf => 1

instance sumcheckArithmetizationSystem_eqIdxFintype {d s r : ℕ}
    (H : Finset F) (κ : (Fin d → H) → F) (a : Fin d → F)
    (hd : 0 < d) (hwindow : 2 * d * s ≤ r) :
    Fintype (sumcheckArithmetizationSystem H κ a hd hwindow).EqIdx :=
  inferInstanceAs (Fintype (SumcheckEquationTag d × (Fin d → F)))

@[simp] theorem sumcheckArithmetizationSystem_activeDep {d s r : ℕ}
    (H : Finset F) (κ : (Fin d → H) → F) (a : Fin d → F)
    (hd : 0 < d) (hwindow : 2 * d * s ≤ r) (e) :
    (sumcheckArithmetizationSystem H κ a hd hwindow).activeDep e = 1 := rfl

@[simp] theorem sumcheckArithmetizationSystem_coreDep_path {d s r : ℕ}
    (H : Finset F) (κ : (Fin d → H) → F) (a : Fin d → F)
    (hd : 0 < d) (hwindow : 2 * d * s ≤ r) (k : Fin (d - 1))
    (x : Fin d → F) :
    (sumcheckArithmetizationSystem H κ a hd hwindow).coreDep
        (SumcheckEquationTag.path k, x) = 0 := rfl

/-! ### Honest completeness -/

/-- **DFKRS Lemma 5.7, completeness.** If the old active assignment is represented
by an LDF `E` and the claimed root value is its condensed sum, then the
product-terminal stage LDF satisfies every generated root, path and leaf
equation. The hypothesis `hfit` bounds the degree of the stage LDF by the upper degree
`r` of the new domain. -/
theorem sumcheckArithmetizationSystem_complete {d s r : ℕ} (H : Finset F)
    (κ : (Fin d → H) → F) (a : Fin d → F) (ha : Function.Injective a)
    (hd : 0 < d) (hwindow : 2 * d * s ≤ r)
    (E : LDF F d s)
    (chain : DHK.Sumcheck.PolynomialHonestChain H d
      (sumcheckProductTerminalPolynomial H κ E))
    (target : F)
    (htarget : target =
      ∑ y : Fin d → H, κ y * E.eval
        (DHK.ReedMuller.LDE.GridPoint.val y))
    (hfit : d * (H.card - 1) + s + (d - 1) ≤ r) :
    ∃ A : (sumcheckArithmetizationSystem H κ a hd hwindow).Assignment,
      ∀ e, A.satisfies (sumcheckArithmetizationSystem H κ a hd hwindow) e := by
  let f₀ := sumcheckProductStageLDF H κ E chain a ha
  let f := f₀.ofLE hfit
  let core : SumcheckCore (F := F) d → F :=
    fun c =>
      match c with
      | Sum.inl _ => target
      | Sum.inr x => E.eval x
  refine ⟨{ active := fun _ => f, core := core }, ?_⟩
  intro e
  rcases e with ⟨tag, x⟩
  cases tag with
  | root =>
      change
        ((∑ z : H,
          f.eval (sumcheckStageNode a ⟨0, hd⟩
            (sumcheckZeroTail (by omega)
              (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)))) -
            core (Sum.inl ())) = 0)
      have hroot :
          (∑ z : H, f.eval (sumcheckStageNode a ⟨0, hd⟩
            (sumcheckZeroTail (by omega)
              (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))))) = target := by
        calc
          _ = ∑ z : H, f₀.eval (sumcheckStageNode a ⟨0, hd⟩
              (sumcheckZeroTail (by omega)
                (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)))) := by
            simp [f]
          _ = ∑ z : H,
              (sumcheckProductPartialLDF H κ E chain 1).eval
                (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F)) := by
            apply Finset.sum_congr rfl
            intro z _hz
            exact sumcheckProductStageLDF_eval_zeroTail H κ E chain a ha
              ⟨0, hd⟩ (Fin.snoc (Fin.elim0 : Fin 0 → F) (z : F))
          _ = ∑ y : Fin d → H, κ y * E.eval
              (DHK.ReedMuller.LDE.GridPoint.val y) :=
            sumcheckProductPartialLDF_root H κ E chain hd
          _ = target := htarget.symm
      rw [hroot]
      simp [core]
  | path k =>
      let u : Fin (k.val + 1) → F :=
        fun i => x (Fin.castLE (by omega) i)
      change f.eval (sumcheckStageNode a (sumcheckPathStage k)
          (sumcheckZeroTail (by omega) u)) -
          ∑ z : H, f.eval (sumcheckStageNode a (sumcheckPathNext k)
            (sumcheckZeroTail (by omega) (Fin.snoc u (z : F)))) = 0
      have hleft :
          f.eval (sumcheckStageNode a (sumcheckPathStage k)
            (sumcheckZeroTail (by omega) u)) =
            (sumcheckProductPartialLDF H κ E chain (k.val + 1)).eval u := by
        simp [f]
        exact sumcheckProductStageLDF_eval_zeroTail H κ E chain a ha
          (sumcheckPathStage k) u
      have hright :
          (∑ z : H, f.eval (sumcheckStageNode a (sumcheckPathNext k)
            (sumcheckZeroTail (by omega) (Fin.snoc u (z : F))))) =
            ∑ z : H, (sumcheckProductPartialLDF H κ E chain
              (k.val + 1 + 1)).eval (Fin.snoc u (z : F)) := by
        apply Finset.sum_congr rfl
        intro z _hz
        simp [f]
        exact sumcheckProductStageLDF_eval_zeroTail H κ E chain a ha
          (sumcheckPathNext k) (Fin.snoc u (z : F))
      have hchain :
          (sumcheckProductPartialLDF H κ E chain (k.val + 1)).eval u =
            ∑ z : H, (sumcheckProductPartialLDF H κ E chain
              (k.val + 1 + 1)).eval (Fin.snoc u (z : F)) :=
        sumcheckProductPartialLDF_path H κ E chain (k := k.val)
          (by omega) u
      rw [hleft, hright, hchain]
      ring
  | leaf =>
      change f.eval (sumcheckStageNode a (sumcheckLeafStage hd) x) -
          (sumcheckKappaLDF H κ).eval x * core (Sum.inr x) = 0
      have hleaf :
          f.eval (sumcheckStageNode a (sumcheckLeafStage hd) x) =
            (sumcheckKappaLDF H κ).eval x * E.eval x := by
        simp [f, sumcheckLeafStage]
        exact sumcheckProductStageLDF_eval_leaf H κ E chain a ha hd x
      rw [hleaf]
      simp [core]

end
end
