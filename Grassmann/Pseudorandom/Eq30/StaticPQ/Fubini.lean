import Grassmann.Pseudorandom.Eq30.StaticPQ.Shear
import Grassmann.Pseudorandom.Section7.BlockAverages

/-!
# Static P/Q finite Fubini for TR18-006 §7

This file regroups the cleaned static coordinates into the coordinates left unchanged by the
equation-(30) shear and the two private `P` and `Q` copies. It gives one assignment equivalence
(`cleanKStaticRestPThenQAssignmentEquiv`) and one averaging identity
(`avg_cleanKStatic_eq_avg_rest_P_Q`), so that later arguments do not case-split through the
ten-level nested sum type of static coordinates.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/-- The cleaned static coordinates outside the three duplicated private
`Delta_[2:m]`, `Omega₁`, and `Omega₂` blocks. -/
abbrev CleanKStaticRestIndex
    (g rRows v gamma gammaBar w psi7b : ℕ) :=
  (((((Fin g ⊕ Fin rRows) ⊕ Fin v) ⊕ Fin gamma) ⊕ Fin gammaBar) ⊕ Fin w) ⊕
    Fin psi7b

instance instDecidableEqCleanKStaticRestIndex
    (g rRows v gamma gammaBar w psi7b : ℕ) :
    DecidableEq (CleanKStaticRestIndex g rRows v gamma gammaBar w psi7b) := by
  exact Classical.decEq _

/-- Assignment on the cleaned static coordinates untouched by the P/Q shear. -/
abbrev CleanKStaticRestAssignment
    (V : Type v) (g rRows vDim gamma gammaBar w psi7b : ℕ) :=
  CleanKStaticRestIndex g rRows vDim gamma gammaBar w psi7b → V

/-- Assignment on one copy of the three private equation-(30) blocks. -/
abbrev CleanKStaticPrivateAssignment
    (V : Type v) (deltaTail omega1 omega2 : ℕ) :=
  CleanKStaticPrivatePQIndex deltaTail omega1 omega2 → V

/-- Regrouping of the cleaned static index set into unchanged, private P, and private Q
coordinates. -/
def cleanKStaticRestPQIndexEquiv
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b ≃
      CleanKStaticRestIndex g rRows v gamma gammaBar w psi7b ⊕
        (CleanKStaticPrivatePQIndex deltaTail omega1 omega2 ⊕
          CleanKStaticPrivatePQIndex deltaTail omega1 omega2) where
  toFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inl i)))))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inl (Sum.inr i)))))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inl (Sum.inr i))))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr (Sum.inl i))))))) =>
        Sum.inr (Sum.inl (Sum.inl (Sum.inl i)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr (Sum.inr i))))))) =>
        Sum.inr (Sum.inr (Sum.inl (Sum.inl i)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr (Sum.inl i)))))) =>
        Sum.inr (Sum.inl (Sum.inl (Sum.inr i)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr (Sum.inr i)))))) =>
        Sum.inr (Sum.inr (Sum.inl (Sum.inr i)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr (Sum.inl i))))) =>
        Sum.inr (Sum.inl (Sum.inr i))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl
        (Sum.inr (Sum.inr i))))) =>
        Sum.inr (Sum.inr (Sum.inr i))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
    | Sum.inl (Sum.inl (Sum.inr i)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
    | Sum.inl (Sum.inr i) =>
        Sum.inl (Sum.inl (Sum.inr i))
    | Sum.inr i =>
        Sum.inl (Sum.inr i)
  invFun
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inl (Sum.inl i))))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inl (Sum.inr i))))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inr i)))))))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))
    | Sum.inl (Sum.inl (Sum.inl (Sum.inr i))) =>
        Sum.inl (Sum.inl (Sum.inr i))
    | Sum.inl (Sum.inl (Sum.inr i)) =>
        Sum.inl (Sum.inr i)
    | Sum.inr (Sum.inl (Sum.inl (Sum.inl i))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl i)))))))
    | Sum.inr (Sum.inl (Sum.inl (Sum.inr i))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl i))))))
    | Sum.inr (Sum.inl (Sum.inr i)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl i)))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inl i))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr i)))))))
    | Sum.inr (Sum.inr (Sum.inl (Sum.inr i))) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr i))))))
    | Sum.inr (Sum.inr (Sum.inr i)) =>
        Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr i)))))
    | Sum.inl (Sum.inr i) => Sum.inr i
  left_inv x := by
    rcases x with x | i
    · rcases x with x | i
      · rcases x with x | i
        · rcases x with x | i
          · rcases x with x | i
            · rcases x with x | i
              · rcases x with x | i
                · rcases x with x | i
                  · rcases x with i | i <;> rfl
                  · rfl
                · rcases i with i | i <;> rfl
              · rcases i with i | i <;> rfl
            · rcases i with i | i <;> rfl
          · rfl
        · rfl
      · rfl
    · rfl
  right_inv x := by
    rcases x with x | x
    · rcases x with x | i
      · rcases x with x | i
        · rcases x with x | i
          · rcases x with x | i
            · rcases x with x | i
              · rcases x with i | i <;> rfl
              · rfl
            · rfl
          · rfl
        · rfl
      · rfl
    · rcases x with p | q
      · rcases p with p | i
        · rcases p with i | i <;> rfl
        · rfl
      · rcases q with q | i
        · rcases q with i | i <;> rfl
        · rfl

/-- Assignment-level version of `cleanKStaticRestPQIndexEquiv`. -/
def cleanKStaticRestPQAssignmentEquiv
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) :
    (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b → V) ≃
      CleanKStaticRestAssignment V g rRows v gamma gammaBar w psi7b ×
        CleanKStaticPrivateAssignment V deltaTail omega1 omega2 ×
          CleanKStaticPrivateAssignment V deltaTail omega1 omega2 :=
  (Equiv.arrowCongr
      (cleanKStaticRestPQIndexEquiv g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b) (Equiv.refl V)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _)
        (Equiv.sumArrowEquivProdArrow _ _ _)))

/-- `cleanKStaticRestPQAssignmentEquiv`, reassociated as `(rest, P), Q` for the three-way finite
Fubini theorem `avg_cleanKStatic_eq_avg_rest_P_Q`. -/
def cleanKStaticRestPThenQAssignmentEquiv
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) :
    (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b → V) ≃
      (CleanKStaticRestAssignment V g rRows v gamma gammaBar w psi7b ×
          CleanKStaticPrivateAssignment V deltaTail omega1 omega2) ×
        CleanKStaticPrivateAssignment V deltaTail omega1 omega2 :=
  (cleanKStaticRestPQAssignmentEquiv g rRows v deltaTail omega1 omega2 gamma
    gammaBar w psi7b V).trans (Equiv.prodAssoc _ _ _).symm

@[simp] theorem cleanKStaticRestPThenQAssignmentEquiv_symm_privateP
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (rest : CleanKStaticRestAssignment V g rRows v gamma gammaBar w psi7b)
    (p q : CleanKStaticPrivateAssignment V deltaTail omega1 omega2)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    (cleanKStaticRestPThenQAssignmentEquiv g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm ((rest, p), q)
        (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) = p slot := by
  rcases slot with (i | i) | i <;> rfl

@[simp] theorem cleanKStaticRestPThenQAssignmentEquiv_symm_privateQ
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v)
    (rest : CleanKStaticRestAssignment V g rRows v gamma gammaBar w psi7b)
    (p q : CleanKStaticPrivateAssignment V deltaTail omega1 omega2)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    (cleanKStaticRestPThenQAssignmentEquiv g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm ((rest, p), q)
        (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) = q slot := by
  rcases slot with (i | i) | i <;> rfl

@[simp] theorem cleanKStaticPQShear_privateP
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (static : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V static
        (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
      static (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b slot) := by
  rcases slot with (i | i) | i <;> rfl

@[simp] theorem cleanKStaticPQShear_privateQ
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (static : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V static
        (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
      static (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) +
        static (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) := by
  rcases slot with (i | i) | i <;> rfl

/-- On the Fubini coordinates, the static shear is exactly `(p,q) ↦
(p,p+q)` on all three private blocks. -/
theorem cleanKStaticPQShear_restPThenQ_private_coordinates
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (rest : CleanKStaticRestAssignment V g rRows v gamma gammaBar w psi7b)
    (p q : CleanKStaticPrivateAssignment V deltaTail omega1 omega2)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    let static :=
      (cleanKStaticRestPThenQAssignmentEquiv g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b V).symm ((rest, p), q)
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V static
        (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) = p slot ∧
      cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V static
        (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) = p slot + q slot := by
  constructor
  · rw [cleanKStaticPQShear_privateP]
    exact cleanKStaticRestPThenQAssignmentEquiv_symm_privateP
      g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b V rest p q slot
  · rw [cleanKStaticPQShear_privateQ]
    rw [cleanKStaticRestPThenQAssignmentEquiv_symm_privateP]
    rw [cleanKStaticRestPThenQAssignmentEquiv_symm_privateQ]

/-- Finite Fubini for cleaned static assignments, with the unchanged coordinates outermost and the
private P and Q copies innermost. -/
theorem avg_cleanKStatic_eq_avg_rest_P_Q
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v} [Fintype V] [Nonempty V]
    (F : (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) → ℝ) :
    Probability.avg F =
      Probability.avg (fun rest : CleanKStaticRestIndex g rRows v gamma gammaBar w
          psi7b → V =>
        Probability.avg (fun p : CleanKStaticPrivatePQIndex deltaTail omega1 omega2 → V =>
          Probability.avg (fun q : CleanKStaticPrivatePQIndex deltaTail omega1 omega2 → V =>
            F ((cleanKStaticRestPThenQAssignmentEquiv g rRows v deltaTail
              omega1 omega2 gamma gammaBar w psi7b V).symm
                ((rest, p), q))))) := by
  exact avg_eq_avg_avg_avg_comp_equiv
    (cleanKStaticRestPThenQAssignmentEquiv g rRows v deltaTail omega1 omega2
      gamma gammaBar w psi7b V) F

/-- Equation-(30) finite Fubini after the measure-preserving static shear. The inner coordinates
are the unsheared P values and the translated `P + Q` values seen by the row-two factor. -/
theorem avg_cleanKStatic_eq_avg_rest_P_Q_comp_shear
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) → ℝ) :
    Probability.avg F =
      Probability.avg (fun rest : CleanKStaticRestAssignment V g rRows v gamma gammaBar
          w psi7b =>
        Probability.avg (fun p : CleanKStaticPrivateAssignment V deltaTail omega1 omega2 =>
          Probability.avg (fun q : CleanKStaticPrivateAssignment V deltaTail omega1 omega2 =>
            F (cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma
              gammaBar w psi7b V
              ((cleanKStaticRestPThenQAssignmentEquiv g rRows v deltaTail
                omega1 omega2 gamma gammaBar w psi7b V).symm
                  ((rest, p), q)))))) := by
  calc
    Probability.avg F = Probability.avg (fun static =>
        F (cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar
          w psi7b V static)) := by
      exact (avg_comp_cleanKStaticPQShear g rRows v deltaTail omega1 omega2
        gamma gammaBar w psi7b F).symm
    _ = _ := avg_cleanKStatic_eq_avg_rest_P_Q g rRows v deltaTail omega1 omega2
      gamma gammaBar w psi7b _

end Grassmann.Pseudorandom
