import Grassmann.Pseudorandom.Eq30.StaticPQ.Fubini

/-!
# Static batches for equation (30)

This file gives the finite-Fubini decomposition of the cleaned static assignment, in the order of
the paper. The `Omega` copies remain outer, while `GammaBar`, `Psi7b`, and the two `Delta_[2:m]`
copies are exposed as the four batches of the successive Cauchy–Schwarz steps
(`avg_cleanKStatic_eq_batch_averages`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

universe v

/-- Static coordinates that remain outer throughout the equation-(30)
Cauchy--Schwarz sequence, before adding the two `Omega` assignments. -/
abbrev CleanKStaticCoreIndex (g rRows vDim gamma w : ℕ) :=
  ((((Fin g ⊕ Fin rRows) ⊕ Fin vDim) ⊕ Fin gamma) ⊕ Fin w)

/-- Values on the static coordinates that are not discharged by the
equation-(30) batchwise Cauchy--Schwarz argument. -/
abbrev CleanKStaticCoreAssignment
    (V : Type v) (g rRows vDim gamma w : ℕ) :=
  CleanKStaticCoreIndex g rRows vDim gamma w → V

/-- Values on the two `Omega` blocks in one private static copy. -/
abbrev CleanKStaticOmegaAssignment (V : Type v) (omega1 omega2 : ℕ) :=
  (Fin omega1 ⊕ Fin omega2) → V

/-- Values on one `Delta_[2:m]` block. -/
abbrev CleanKStaticDeltaAssignment (V : Type v) (deltaTail : ℕ) :=
  Fin deltaTail → V

/-- The variables that remain outer after exposing all four Cauchy–Schwarz batches. -/
abbrev CleanKStaticOuterAssignment
    (V : Type v) (g rRows vDim omega1 omega2 gamma w : ℕ) :=
  (CleanKStaticCoreAssignment V g rRows vDim gamma w ×
      CleanKStaticOmegaAssignment V omega1 omega2) ×
    CleanKStaticOmegaAssignment V omega1 omega2

/-- Paper-ordered static assignments: outer variables, `GammaBar`, `Psi7b`,
the P-copy `Delta_[2:m]`, and the Q-copy `Delta_[2:m]`. -/
abbrev CleanKStaticBatchAssignment
    (V : Type v)
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :=
  ((((CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w ×
      (Fin gammaBar → V)) ×
    (Fin psi7b → V)) ×
    CleanKStaticDeltaAssignment V deltaTail) ×
    CleanKStaticDeltaAssignment V deltaTail)

/-- Move `GammaBar` past `w` and expose both `GammaBar` and `Psi7b` at the right edge of the
cleaned static rest index set `CleanKStaticRestIndex`. -/
def cleanKStaticRestBatchIndexEquiv
    (g rRows vDim gamma gammaBar w psi7b : ℕ) :
    CleanKStaticRestIndex g rRows vDim gamma gammaBar w psi7b ≃
      (CleanKStaticCoreIndex g rRows vDim gamma w ⊕ Fin gammaBar) ⊕
        Fin psi7b where
  toFun
    | Sum.inl (Sum.inl (Sum.inl base)) =>
        Sum.inl (Sum.inl (Sum.inl base))
    | Sum.inl (Sum.inl (Sum.inr gammaBarValue)) =>
        Sum.inl (Sum.inr gammaBarValue)
    | Sum.inl (Sum.inr wValue) =>
        Sum.inl (Sum.inl (Sum.inr wValue))
    | Sum.inr psiValue => Sum.inr psiValue
  invFun
    | Sum.inl (Sum.inl (Sum.inl base)) =>
        Sum.inl (Sum.inl (Sum.inl base))
    | Sum.inl (Sum.inl (Sum.inr wValue)) =>
        Sum.inl (Sum.inr wValue)
    | Sum.inl (Sum.inr gammaBarValue) =>
        Sum.inl (Sum.inl (Sum.inr gammaBarValue))
    | Sum.inr psiValue => Sum.inr psiValue
  left_inv x := by
    rcases x with ((base | gammaBarValue) | wValue) | psiValue <;> rfl
  right_inv x := by
    rcases x with ((base | wValue) | gammaBarValue) | psiValue <;> rfl

/-- Assignment-level form of `cleanKStaticRestBatchIndexEquiv`: a cleaned static rest assignment
splits into its core, `GammaBar` and `Psi7b` values. -/
def cleanKStaticRestBatchAssignmentEquiv
    (g rRows vDim gamma gammaBar w psi7b : ℕ) (V : Type v) :
    CleanKStaticRestAssignment V g rRows vDim gamma gammaBar w psi7b ≃
      (CleanKStaticCoreAssignment V g rRows vDim gamma w ×
          (Fin gammaBar → V)) ×
        (Fin psi7b → V) :=
  (Equiv.arrowCongr
      (cleanKStaticRestBatchIndexEquiv g rRows vDim gamma gammaBar w psi7b)
      (Equiv.refl V)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.sumArrowEquivProdArrow _ _ _)
        (Equiv.refl _)))

/-- Split one private static assignment into its `Delta_[2:m]` values and the
two retained `Omega` blocks. -/
def cleanKStaticPrivateDeltaOmegaAssignmentEquiv
    (deltaTail omega1 omega2 : ℕ) (V : Type v) :
    CleanKStaticPrivateAssignment V deltaTail omega1 omega2 ≃
      CleanKStaticDeltaAssignment V deltaTail ×
        CleanKStaticOmegaAssignment V omega1 omega2 :=
  (Equiv.arrowCongr (Equiv.sumAssoc _ _ _) (Equiv.refl V)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- The equivalence between cleaned static assignments and assignments in the batch order of
equation (30) (`CleanKStaticBatchAssignment`). -/
def cleanKStaticBatchAssignmentEquiv
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) :
    (CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
        gammaBar w psi7b → V) ≃
      CleanKStaticBatchAssignment V g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b := by
  let rest := cleanKStaticRestBatchAssignmentEquiv
    g rRows vDim gamma gammaBar w psi7b V
  let privateSplit := cleanKStaticPrivateDeltaOmegaAssignmentEquiv
    deltaTail omega1 omega2 V
  let split :=
    (cleanKStaticRestPThenQAssignmentEquiv g rRows vDim deltaTail omega1
      omega2 gamma gammaBar w psi7b V).trans
      (Equiv.prodCongr (Equiv.prodCongr rest privateSplit) privateSplit)
  let reorder :
      ((((CleanKStaticCoreAssignment V g rRows vDim gamma w ×
          (Fin gammaBar → V)) ×
        (Fin psi7b → V)) ×
        (CleanKStaticDeltaAssignment V deltaTail ×
          CleanKStaticOmegaAssignment V omega1 omega2)) ×
        (CleanKStaticDeltaAssignment V deltaTail ×
          CleanKStaticOmegaAssignment V omega1 omega2)) ≃
        CleanKStaticBatchAssignment V g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b := {
    toFun := fun
      ⟨⟨⟨⟨core, gammaBarValues⟩, psiValues⟩, ⟨deltaP, omegaP⟩⟩,
        deltaQ, omegaQ⟩ =>
      ((((((core, omegaP), omegaQ), gammaBarValues), psiValues), deltaP),
        deltaQ)
    invFun := fun
      ⟨⟨⟨⟨⟨⟨core, omegaP⟩, omegaQ⟩, gammaBarValues⟩, psiValues⟩,
        deltaP⟩, deltaQ⟩ =>
      ((((core, gammaBarValues), psiValues), (deltaP, omegaP)),
        (deltaQ, omegaQ))
    left_inv := by
      rintro ⟨⟨⟨⟨core, gammaBarValues⟩, psiValues⟩,
        ⟨deltaP, omegaP⟩⟩, deltaQ, omegaQ⟩
      rfl
    right_inv := by
      rintro ⟨⟨⟨⟨⟨⟨core, omegaP⟩, omegaQ⟩, gammaBarValues⟩, psiValues⟩,
        deltaP⟩, deltaQ⟩
      rfl }
  exact split.trans reorder

/-- Reconstructing a batched static assignment reads the exposed `Psi7b`
assignment on the `Psi7b` coordinates. -/
@[simp] theorem cleanKStaticBatchAssignmentEquiv_symm_psi
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (psi : Fin psi7b) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))
          (Sum.inr psi) = psiValues psi := by
  rfl

/-- Changing the exposed `Psi7b` assignment leaves every other reconstructed
static coordinate unchanged. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonPsi
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues psiValues' : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail) :
    (fun rest =>
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))
            (Sum.inl rest)) =
      fun rest =>
        (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
            gamma gammaBar w psi7b V).symm
              (((((outer, gammaBarValues), psiValues'), deltaP), deltaQ))
              (Sum.inl rest) := by
  funext rest
  rcases rest with rest | wValue
  · rcases rest with rest | gammaBarValue
    · rcases rest with rest | gammaValue
      · rcases rest with rest | omega2Value
        · rcases rest with rest | omega1Value
          · rcases rest with rest | deltaValue
            · rcases rest with rest | vValue
              · rcases rest with gValue | rowValue <;> rfl
              · rfl
            · rcases deltaValue with deltaPValue | deltaQValue <;> rfl
          · rcases omega1Value with omegaPValue | omegaQValue <;> rfl
        · rcases omega2Value with omegaPValue | omegaQValue <;> rfl
      · rfl
    · rfl
  · rfl

/-- Reconstructing a batched static assignment reads the exposed P-Delta
assignment on the P copy of `Delta_[2:m]`. -/
@[simp] theorem cleanKStaticBatchAssignmentEquiv_symm_pDelta
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (delta : Fin deltaTail) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ))
          (cleanKStaticDeltaTailPIndex g rRows vDim deltaTail omega1 omega2
            gamma gammaBar w psi7b delta) = deltaP delta := by
  rfl

/-- Changing the exposed P-Delta assignment leaves every coordinate outside
the P copy of `Delta_[2:m]` unchanged. -/
theorem cleanKStaticBatchAssignmentEquiv_symm_nonPDelta
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (outer : CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w)
    (gammaBarValues : Fin gammaBar → V) (psiValues : Fin psi7b → V)
    (deltaP deltaP' deltaQ : CleanKStaticDeltaAssignment V deltaTail)
    (static : CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2
      gamma gammaBar w psi7b)
    (hstatic : ∀ delta,
      static ≠ cleanKStaticDeltaTailPIndex g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b delta) :
    (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm
          (((((outer, gammaBarValues), psiValues), deltaP), deltaQ)) static =
      (cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1 omega2
          gamma gammaBar w psi7b V).symm
            (((((outer, gammaBarValues), psiValues), deltaP'), deltaQ)) static := by
  rcases static with rest | psiValue
  · rcases rest with rest | wValue
    · rcases rest with rest | gammaBarValue
      · rcases rest with rest | gammaValue
        · rcases rest with rest | omega2Value
          · rcases rest with rest | omega1Value
            · rcases rest with rest | deltaValue
              · rcases rest with rest | vValue
                · rcases rest with gValue | rowValue <;> rfl
                · rfl
              · rcases deltaValue with deltaPValue | deltaQValue
                · exact False.elim (hstatic deltaPValue rfl)
                · rfl
            · rcases omega1Value with omegaPValue | omegaQValue <;> rfl
          · rcases omega2Value with omegaPValue | omegaQValue <;> rfl
        · rfl
      · rfl
    · rfl
  · rfl

/-- Finite Fubini in the order of the successive equation-(30) Cauchy–Schwarz batches. -/
theorem avg_cleanKStatic_eq_batch_averages
    (g rRows vDim deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v} [Fintype V] [Nonempty V]
    (F : (CleanKAmbientStaticIndex g rRows vDim deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) → ℝ) :
    Probability.avg F =
      Probability.avg (fun outer :
          CleanKStaticOuterAssignment V g rRows vDim omega1 omega2 gamma w =>
        Probability.avg (fun gammaBarValues : Fin gammaBar → V =>
          Probability.avg (fun psiValues : Fin psi7b → V =>
            Probability.avg (fun deltaP : CleanKStaticDeltaAssignment V deltaTail =>
              Probability.avg (fun deltaQ : CleanKStaticDeltaAssignment V deltaTail =>
                F ((cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail
                  omega1 omega2 gamma gammaBar w psi7b V).symm
                    (((((outer, gammaBarValues), psiValues), deltaP),
                      deltaQ)))))))) := by
  let e := cleanKStaticBatchAssignmentEquiv g rRows vDim deltaTail omega1
    omega2 gamma gammaBar w psi7b V
  calc
    Probability.avg F = Probability.avg (fun x => F (e.symm x)) := by
      convert avg_comp_equiv e (fun x => F (e.symm x)) using 1
      simp
    _ = _ := by
      let Outer := CleanKStaticOuterAssignment V g rRows vDim omega1 omega2
        gamma w
      let GammaBar := Fin gammaBar → V
      let Psi := Fin psi7b → V
      let Delta := CleanKStaticDeltaAssignment V deltaTail
      let H : ((((Outer × GammaBar) × Psi) × Delta) × Delta) → ℝ :=
        fun x => F (e.symm x)
      change Probability.avg H = _
      calc
        Probability.avg H = Probability.avg (fun x : (((Outer × GammaBar) × Psi) × Delta) =>
            Probability.avg (fun deltaQ : Delta => H (x, deltaQ))) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun x deltaQ => H (x, deltaQ))
        _ = Probability.avg (fun x : ((Outer × GammaBar) × Psi) =>
            Probability.avg (fun deltaP : Delta =>
              Probability.avg (fun deltaQ : Delta => H ((x, deltaP), deltaQ)))) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun x deltaP => Probability.avg (fun deltaQ : Delta =>
              H ((x, deltaP), deltaQ)))
        _ = Probability.avg (fun x : Outer × GammaBar =>
            Probability.avg (fun psiValues : Psi =>
              Probability.avg (fun deltaP : Delta =>
                Probability.avg (fun deltaQ : Delta =>
                  H (((x, psiValues), deltaP), deltaQ))))) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun x psiValues => Probability.avg (fun deltaP : Delta =>
              Probability.avg (fun deltaQ : Delta =>
                H (((x, psiValues), deltaP), deltaQ))))
        _ = Probability.avg (fun outer : Outer =>
            Probability.avg (fun gammaBarValues : GammaBar =>
              Probability.avg (fun psiValues : Psi =>
                Probability.avg (fun deltaP : Delta =>
                  Probability.avg (fun deltaQ : Delta =>
                    H (((((outer, gammaBarValues), psiValues), deltaP),
                      deltaQ))))))) := by
          exact Probability.avg_prod_eq_avg_avg
            (fun outer gammaBarValues => Probability.avg (fun psiValues : Psi =>
              Probability.avg (fun deltaP : Delta =>
                Probability.avg (fun deltaQ : Delta =>
                  H (((((outer, gammaBarValues), psiValues), deltaP),
                    deltaQ))))))
        _ = _ := by
          rfl

end Grassmann.Pseudorandom
