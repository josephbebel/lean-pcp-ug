import UniqueGames.DKKMS.Statements
import Hardness.ThreeLin.Regular.Sound

/-!
# The regularized instance as a regular `UniqueGames.DKKMS.ThreeLin`

The regularization of a raw `3`-Lin instance `J` with an expander family `E` is built in
`Hardness.ThreeLin.Regular.Construction`.  This file packages it as an instance of
`UniqueGames.DKKMS.ThreeLin`:

* `regInst E J` — the regularized instance as a `UniqueGames.DKKMS.ThreeLin (RV E J) (REq E J)`,
  with `regInst_isRegular` (three distinct variables, every variable in exactly five equations,
  two equations share at most one variable);
* `Presents I E J` — a bundled instance is a relabelled copy of `regInst E J`;
* `Presents.satFrac_eq` — such a copy has the same satisfied fractions;
* `card_REq_eq` — the instance has exactly `eqFactor d · m` equations, where `m` is the number of
  raw equations and `eqFactor d` depends only on the expander degree `d`.
-/

namespace Hardness.ThreeLin.Regular

open UniqueGames.DKKMS

noncomputable section

open Classical

variable {E : ExpanderFamily} {J : RawThreeLin}

variable (E J) in
/-- The regularized instance of `J`: the equations `eqn E J` on the variables `RV E J`, as a
`ThreeLin`. -/
def regInst : ThreeLin (RV E J) (REq E J) where
  vars e := (eqn E J e).vars
  card_vars := card_vars
  rhs e := (eqn E J e).r

/-- The regularized instance is regular: two equations share at most one variable, and every
variable occurs in exactly five equations. -/
theorem regInst_isRegular : (regInst E J).IsRegular where
  thin := fun e e' h => thin e e' h
  degree := fun w => by
    have := deg_eq_five (E := E) (J := J) w
    unfold deg at this
    refine Eq.trans ?_ this
    congr 1

/-- Sum over the three distinct variables of an equation. -/
theorem sum_vars_eq {V : Type*} [DecidableEq V] (t : Tri V)
    (h : t.a ≠ t.b ∧ t.a ≠ t.c ∧ t.b ≠ t.c) (x : V → ZMod 2) :
    ∑ i ∈ t.vars, x i = x t.a + x t.b + x t.c := by
  unfold Tri.vars
  rw [Finset.sum_insert (by simp [h.1, h.2.1]), Finset.sum_pair h.2.2]
  ring

/-- A bundled instance is a relabelled copy of the regularized instance. -/
def Presents (I : BundledThreeLin) (E : ExpanderFamily) (J : RawThreeLin) : Prop :=
  ∃ (eV : RV E J ≃ Fin I.n) (eE : REq E J ≃ Fin I.m), ∀ e : REq E J,
    I.inst.vars (eE e) = (eqn E J e).vars.map eV.toEmbedding ∧ I.inst.rhs (eE e) = (eqn E J e).r

/-- The regularized instance relabelled along given numberings of variables and equations. -/
def bundleOf {n m : ℕ} (eV : RV E J ≃ Fin n) (eE : REq E J ≃ Fin m) : BundledThreeLin where
  n := n
  m := m
  inst :=
    { vars := fun e => (eqn E J (eE.symm e)).vars.map eV.toEmbedding
      card_vars := fun e => by rw [Finset.card_map]; exact card_vars _
      rhs := fun e => (eqn E J (eE.symm e)).r }
  regular := by
    constructor
    · intro e e' hne
      show ((eqn E J (eE.symm e)).vars.map eV.toEmbedding ∩
        (eqn E J (eE.symm e')).vars.map eV.toEmbedding).card ≤ 1
      rw [← Finset.map_inter, Finset.card_map]
      exact thin _ _ (fun h => hne (eE.symm.injective h))
    · intro i
      have h := deg_eq_five (E := E) (J := J) (eV.symm i)
      unfold deg at h
      refine Eq.trans ?_ h
      refine Finset.card_bij (fun e _ => eE.symm e) ?_ ?_ ?_
      · intro e he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        change i ∈ (eqn E J (eE.symm e)).vars.map eV.toEmbedding at he
        rw [Finset.mem_map_equiv] at he
        exact he
      · intro e _ e' _ h; exact eE.symm.injective h
      · intro e he
        refine ⟨eE e, ?_, eE.symm_apply_apply e⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        change i ∈ (eqn E J (eE.symm (eE e))).vars.map eV.toEmbedding
        rw [Finset.mem_map_equiv, eE.symm_apply_apply]
        exact he

theorem presents_bundleOf {n m : ℕ} (eV : RV E J ≃ Fin n) (eE : REq E J ≃ Fin m) :
    Presents (bundleOf eV eE) E J := by
  refine ⟨eV, eE, fun e => ?_⟩
  show (eqn E J (eE.symm (eE e))).vars.map eV.toEmbedding = _ ∧ (eqn E J (eE.symm (eE e))).r = _
  rw [eE.symm_apply_apply]
  exact ⟨rfl, rfl⟩

/-- Every regularized instance has a relabelled copy as a `BundledThreeLin`. -/
theorem exists_presents (E : ExpanderFamily) (J : RawThreeLin) :
    ∃ I : BundledThreeLin, Presents I E J :=
  ⟨_, presents_bundleOf (Fintype.equivFin (RV E J)) (Fintype.equivFin (REq E J))⟩

/-- **Value transfer.**  If `I` presents the regularized instance along a variable numbering `eV`,
the fraction of equations of `I` satisfied by `x` is the fraction of equations of the regularized
instance satisfied by `x ∘ eV`. -/
theorem Presents.satFrac_eq {I : BundledThreeLin} (h : Presents I E J) :
    ∃ (eV : RV E J ≃ Fin I.n), ∀ x : Fin I.n → ZMod 2,
      I.inst.satFrac x = (satCount (x ∘ eV) : ℝ) / (Fintype.card (REq E J) : ℝ) := by
  obtain ⟨eV, eE, he⟩ := h
  refine ⟨eV, fun x => ?_⟩
  unfold ThreeLin.satFrac satCount
  have hcard : Fintype.card (Fin I.m) = Fintype.card (REq E J) := (Fintype.card_congr eE).symm
  rw [hcard]
  congr 1
  have : (Finset.univ.filter fun e : Fin I.m => I.inst.Satisfies x e) =
      (Finset.univ.filter fun e : REq E J => (eqn E J e).Sat (x ∘ eV)).map eE.toEmbedding := by
    ext e
    obtain ⟨e', rfl⟩ := eE.surjective e
    rw [Finset.mem_map_equiv, Equiv.symm_apply_apply]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ThreeLin.satisfies_iff, (he e').1, (he e').2, Finset.sum_map, sum_vars_eq _ (distinct e')]
    rfl
  rw [this, Finset.card_map]

/-! ## The equation count -/

/-- The number of equations per raw equation, for expander degree `d`. -/
def eqFactor (d : ℕ) : ℕ := 1 + 4 * (6 * d + 3) + 22 * ((3 * d + 6) + 15 * (6 * d + 3))

theorem card_REq_eq : Fintype.card (REq E J) = eqFactor E.degree * J.length := by
  simp only [REq, CoreId, PadId, Occ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    eqFactor]
  ring

theorem one_le_eqFactor (d : ℕ) : 1 ≤ eqFactor d := by unfold eqFactor; omega

end

end Hardness.ThreeLin.Regular
