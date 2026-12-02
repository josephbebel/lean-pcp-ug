import PCP.DFKRS.Foundations
import Probability.Events.Basic
import PCP.ABSSW.LDT.Weighted

namespace PCP.ABSSW

variable {F : Type*} [Field F]


example (c m1 : ℕ) : Fin c × Fin m1 ≃ Fin (c * m1) :=
  finProdFinEquiv

example {c m1 : ℕ} (e : Fin c × Fin m1 ≃ Fin (c * m1))
    (Q : MvPolynomial (Fin (c * m1)) F)
    (w : Fin c × Fin m1 → F) :
    MvPolynomial.eval w (MvPolynomial.rename e.symm Q) =
      MvPolynomial.eval (fun i => w (e.symm i)) Q := by
  rw [MvPolynomial.eval_rename]
  rfl

example {c m1 : ℕ} (e : Fin c × Fin m1 ≃ Fin (c * m1))
    (Q : MvPolynomial (Fin (c * m1)) F) :
    (MvPolynomial.rename e.symm Q).totalDegree = Q.totalDegree := by
  simpa only [MvPolynomial.renameEquiv_apply] using
    MvPolynomial.totalDegree_renameEquiv e.symm Q

example {ι : Type*} {n c : ℕ} (e : ι ≃ Fin n) (f : (ι → F) → F)
    (alpha : Fin (c + 2) ↪ F) (u v : Fin n → F) :
    weightedLowDegreeTestValue alpha
      (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) u v =
      weightedLowDegreeTestValue alpha f
        (coordinateFunctionEquiv e u) (coordinateFunctionEquiv e v) := by
  unfold weightedLowDegreeTestValue coordinateFunctionEquiv
  congr 3

theorem weightedReject_eventProb_reindex {ι : Type} {n c : ℕ} [Fintype ι]
    [Fintype F] (e : ι ≃ Fin n) (f : (ι → F) → F) :
    let ePoint := coordinateFunctionEquiv (F := F) e
    letI : Fintype (ι → F) := Fintype.ofEquiv (Fin n → F) ePoint
    Probability.eventProb (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
      weightedLowDegreeTestValue p.2
        (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 ≠ 0) =
      Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
  let ePoint := coordinateFunctionEquiv (F := F) e
  let _ : Fintype (ι → F) := Fintype.ofEquiv (Fin n → F) ePoint
  let eSample := (ePoint.prodCongr ePoint).prodCongr (Equiv.refl (Fin (c + 2) ↪ F))
  let E : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) → Prop := fun p =>
    weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0
  have hevent : (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
      weightedLowDegreeTestValue p.2
        (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 ≠ 0) =
      fun p => E (eSample p) := by
    funext p
    change (weightedLowDegreeTestValue p.2
      (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 ≠ 0) =
      (weightedLowDegreeTestValue p.2 f
        (coordinateFunctionEquiv e p.1.1) (coordinateFunctionEquiv e p.1.2) ≠ 0)
    rw [show weightedLowDegreeTestValue p.2
        (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 =
        weightedLowDegreeTestValue p.2 f
          (coordinateFunctionEquiv e p.1.1) (coordinateFunctionEquiv e p.1.2) by
          unfold weightedLowDegreeTestValue coordinateFunctionEquiv
          congr 3]
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv eSample E]

theorem pointError_eventProb_reindex {ι : Type} {n : ℕ} [Fintype ι]
    [Fintype F] (e : ι ≃ Fin n) (f : (ι → F) → F)
    (Q : MvPolynomial (Fin n) F) :
    let ePoint := coordinateFunctionEquiv (F := F) e
    letI : Fintype (ι → F) := Fintype.ofEquiv (Fin n → F) ePoint
    Probability.eventProb (fun x : Fin n → F =>
      f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) =
      Probability.eventProb (fun w : ι → F => f w ≠
        MvPolynomial.eval w (MvPolynomial.rename e.symm Q)) := by
  let ePoint := coordinateFunctionEquiv (F := F) e
  let _ : Fintype (ι → F) := Fintype.ofEquiv (Fin n → F) ePoint
  let E : (ι → F) → Prop := fun w => f w ≠
    MvPolynomial.eval w (MvPolynomial.rename e.symm Q)
  have hevent : (fun x : Fin n → F =>
      f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) =
      fun x => E (ePoint x) := by
    funext x
    change (f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) =
      (f (coordinateFunctionEquiv e x) ≠
        MvPolynomial.eval (coordinateFunctionEquiv e x)
          (MvPolynomial.rename e.symm Q))
    rw [MvPolynomial.eval_rename]
    congr 1
    apply congrArg (fun y : Fin n → F => MvPolynomial.eval y Q)
    funext j
    simp [coordinateFunctionEquiv]
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv ePoint E]

theorem weightedLowDegreeTest_soundness_fin_of_reindexed {ι : Type} {n c : ℕ}
    [Fintype ι] [Fintype F] (e : ι ≃ Fin n) (f : (ι → F) → F)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F) :
    let ePoint := coordinateFunctionEquiv (F := F) e
    letI : Fintype (ι → F) := Fintype.ofEquiv (Fin n → F) ePoint
    ∀ hsmall :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤ 1 / 100000,
      ∃ Q : MvPolynomial (Fin n) F,
      Q.totalDegree ≤ c ∧
        Probability.eventProb (fun x : Fin n → F =>
          f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) ≤
          2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
      Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
              weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
  dsimp
  let ePoint := coordinateFunctionEquiv (F := F) e
  letI : Fintype (ι → F) := Fintype.ofEquiv (Fin n → F) ePoint
  intro hsmall
  let f' : (Fin n → F) → F := fun x => f (coordinateFunctionEquiv e x)
  have hsmall' :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f' p.1.1 p.1.2 ≠ 0) ≤ 1 / 100000 := by
    dsimp [f']
    have hreindex := weightedReject_eventProb_reindex (c := c) e f
    simp only [ne_eq] at hreindex ⊢
    rw [hreindex]
    exact hsmall
  obtain ⟨Q, hQdegree, hQdist⟩ := weightedLowDegreeTest_soundness
    (F := F) (m := n) (c := c) f' hroom hfield hsmall'
  refine ⟨Q, hQdegree, ?_⟩
  dsimp [f'] at hQdist ⊢
  calc
    Probability.eventProb (fun x : Fin n → F =>
        f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) ≤
        2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
            weightedLowDegreeTestValue p.2
              (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 ≠ 0) := hQdist
    _ = 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
      rw [weightedReject_eventProb_reindex (c := c) e f]

example {c m1 : ℕ} [Fintype F] (f : (Fin c × Fin m1 → F) → F)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
          (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤ 1 / 100000) :
    ∃ P : MvPolynomial (Fin c × Fin m1) F,
      P.totalDegree ≤ c ∧
        Probability.eventProb (fun w : Fin c × Fin m1 → F =>
          f w ≠ MvPolynomial.eval w P) ≤
          2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.eventProb (fun p : ((Fin c × Fin m1 → F) × (Fin c × Fin m1 → F)) ×
              (Fin (c + 2) ↪ F) =>
              weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
  exact weightedLowDegreeTest_soundness_of_equiv (F := F)
    (ι := Fin c × Fin m1) (n := c * m1) (c := c)
    finProdFinEquiv f hroom hfield hsmall

end PCP.ABSSW
