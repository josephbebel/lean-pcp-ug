import Grassmann.HGraph.BasisInvariant
import Grassmann.HGraph.CharacterOrthogonality
import Grassmann.Pseudorandom.Section7.BlockCoordinates

/-!
# Static P/Q shear

In §7 of Khot–Minzer–Safra (ECCC TR18-006), the private expectations in equation (30) are exposed
by the changes of variables `(p,q) ↦ (p,p+q)` on the three duplicated static blocks `Δ_[2:m]`,
`Ω₁` and `Ω₂`. This file names the `P` and `Q` copies of these coordinates in the static index
type `CleanKAmbientStaticIndex`, defines the simultaneous shear `cleanKStaticPQShear` and the
`Q`-collapse `cleanKStaticPrivateQCollapse` (the `P` copies set to zero), and proves:

* the shear is an involution and preserves uniform averages (`avg_comp_cleanKStaticPQShear`);
* it changes only `Q` copies (`cleanKStaticPQShear_eq_self_or_privateQ`);
* for coefficients that agree on matched `P` and `Q` copies, the linear combination of the sheared
  assignment equals that of the `Q`-collapsed assignment
  (`sum_smul_cleanKStaticPQShear_eq_privateQCollapse`).
-/

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

noncomputable section

universe v

/-- The P copy of a `Δ_[2:m]` coordinate in the cleaned static ambient. -/
def cleanKStaticDeltaTailPIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin deltaTail) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inl (Sum.inr (Sum.inl i)))))))

/-- The Q copy of a `Δ_[2:m]` coordinate in the cleaned static ambient. -/
def cleanKStaticDeltaTailQIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin deltaTail) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inl (Sum.inr (Sum.inr i)))))))

/-- The P copy of an `Ω₁` coordinate in the cleaned static ambient. -/
def cleanKStaticOmega1PIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin omega1) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inr (Sum.inl i))))))

/-- The Q copy of an `Ω₁` coordinate in the cleaned static ambient. -/
def cleanKStaticOmega1QIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin omega1) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inr (Sum.inr i))))))

/-- The P copy of an `Ω₂` coordinate in the cleaned static ambient. -/
def cleanKStaticOmega2PIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin omega2) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inr (Sum.inl i)))))

/-- The Q copy of an `Ω₂` coordinate in the cleaned static ambient. -/
def cleanKStaticOmega2QIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (i : Fin omega2) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b :=
  Sum.inl (Sum.inl (Sum.inl (Sum.inl
    (Sum.inr (Sum.inr i)))))

/-- The three duplicated private static blocks in the order used by equation
(30). -/
abbrev CleanKStaticPrivatePQIndex (deltaTail omega1 omega2 : ℕ) :=
  (Fin deltaTail ⊕ Fin omega1) ⊕ Fin omega2

/-- Uniform P-copy injection for the three private static blocks. -/
def cleanKStaticPrivatePIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    CleanKStaticPrivatePQIndex deltaTail omega1 omega2 →
      CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b
  | Sum.inl (Sum.inl i) =>
      cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i
  | Sum.inl (Sum.inr i) =>
      cleanKStaticOmega1PIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b i
  | Sum.inr i =>
      cleanKStaticOmega2PIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b i

/-- Uniform Q-copy injection for the three private static blocks. -/
def cleanKStaticPrivateQIndex
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ) :
    CleanKStaticPrivatePQIndex deltaTail omega1 omega2 →
      CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b
  | Sum.inl (Sum.inl i) =>
      cleanKStaticDeltaTailQIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i
  | Sum.inl (Sum.inr i) =>
      cleanKStaticOmega1QIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b i
  | Sum.inr i =>
      cleanKStaticOmega2QIndex g rRows v deltaTail omega1 omega2 gamma gammaBar
        w psi7b i

/-- Direct coordinate form of the characteristic-two shear on one duplicated
assignment block. -/
def twiceAssignmentShearFun (n : ℕ) (V : Type v) [Add V]
    (x : TwiceIndex n → V) : TwiceIndex n → V
  | Sum.inl i => x (Sum.inl i)
  | Sum.inr i => x (Sum.inl i) + x (Sum.inr i)

/-- The direct duplicated-block shear is an involution in characteristic two. -/
theorem twiceAssignmentShearFun_involutive
    (n : ℕ) (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : TwiceIndex n → V) :
    twiceAssignmentShearFun n V (twiceAssignmentShearFun n V x) = x := by
    funext coord
    rcases coord with i | i
    · rfl
    · change x (Sum.inl i) +
        (x (Sum.inl i) + x (Sum.inr i)) = x (Sum.inr i)
      rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]

/-- The characteristic-two shear on one duplicated assignment block. -/
def twiceAssignmentShear (n : ℕ) (V : Type v)
    [AddCommGroup V] [Module F2 V] :
    (TwiceIndex n → V) ≃ (TwiceIndex n → V) where
  toFun := twiceAssignmentShearFun n V
  invFun := twiceAssignmentShearFun n V
  left_inv x := twiceAssignmentShearFun_involutive n V x
  right_inv x := twiceAssignmentShearFun_involutive n V x

/-- A finite uniform average is unchanged by the P/Q shear. -/
theorem avg_comp_twiceAssignmentShear
    (n : ℕ) {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (f : (TwiceIndex n → V) → ℝ) :
    Probability.avg (fun x => f (twiceAssignmentShear n V x)) = Probability.avg f := by
  exact avg_comp_equiv (twiceAssignmentShear n V) f

/-- A matched coefficient pair kills the sheared P variable: over one
duplicated block, the linear combination after `(p,q) ↦ (p,p+q)` is exactly
the Q-only combination. -/
theorem sum_smul_twiceAssignmentShear_eq_sum_q
    (n : ℕ) {V : Type v} [AddCommGroup V] [Module F2 V]
    (coeff : TwiceIndex n → F2) (x : TwiceIndex n → V)
    (hcoeff : ∀ i : Fin n, coeff (Sum.inl i) = coeff (Sum.inr i)) :
    ∑ j : TwiceIndex n, coeff j • twiceAssignmentShearFun n V x j =
      ∑ i : Fin n, coeff (Sum.inr i) • x (Sum.inr i) := by
  classical
  rw [Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change coeff (Sum.inl i) • x (Sum.inl i) +
      coeff (Sum.inr i) • (x (Sum.inl i) + x (Sum.inr i)) =
    coeff (Sum.inr i) • x (Sum.inr i)
  rw [hcoeff i, smul_add, ← add_assoc, add_self_eq_zero_of_f2, zero_add]


/-- Coordinatewise form of the simultaneous equation-(30) shear: `(p,q) ↦ (p,p+q)` on the `P` and
`Q` copies of the `Δ_[2:m]`, `Ω₁` and `Ω₂` coordinates, and the identity elsewhere. -/
def cleanKStaticPQShearFun
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b → V
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inr (Sum.inr i))))))) =>
      x (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inr (Sum.inl i)))))))) +
        x (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inl (Sum.inr (Sum.inr i))))))))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inr (Sum.inr i)))))) =>
      x (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl i))))))) +
        x (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr i)))))))
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inr (Sum.inr i))))) =>
      x (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inl i)))))) +
        x (Sum.inl (Sum.inl (Sum.inl (Sum.inl
          (Sum.inr (Sum.inr i))))))
  | coord => x coord

/-- The direct static P/Q shear is an involution in characteristic two. -/
theorem cleanKStaticPQShearFun_involutive
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) :
    cleanKStaticPQShearFun g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V
        (cleanKStaticPQShearFun g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b V x) = x := by
  funext coord
  rcases coord with coord | i
  · rcases coord with coord | i
    · rcases coord with coord | i
      · rcases coord with coord | i
        · rcases coord with coord | i
          · rcases coord with coord | i
            · rcases coord with coord | i
              · rcases coord with i | i <;> rfl
              · rcases i with i | i
                · rfl
                · change x (cleanKStaticDeltaTailPIndex g rRows v deltaTail
                      omega1 omega2 gamma gammaBar w psi7b i) +
                      (x (cleanKStaticDeltaTailPIndex g rRows v deltaTail
                          omega1 omega2 gamma gammaBar w psi7b i) +
                        x (cleanKStaticDeltaTailQIndex g rRows v deltaTail
                          omega1 omega2 gamma gammaBar w psi7b i)) =
                    x (cleanKStaticDeltaTailQIndex g rRows v deltaTail omega1
                      omega2 gamma gammaBar w psi7b i)
                  rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
            · rcases i with i | i
              · rfl
              · change x (cleanKStaticOmega1PIndex g rRows v deltaTail omega1
                      omega2 gamma gammaBar w psi7b i) +
                      (x (cleanKStaticOmega1PIndex g rRows v deltaTail omega1
                          omega2 gamma gammaBar w psi7b i) +
                        x (cleanKStaticOmega1QIndex g rRows v deltaTail omega1
                          omega2 gamma gammaBar w psi7b i)) =
                    x (cleanKStaticOmega1QIndex g rRows v deltaTail omega1
                      omega2 gamma gammaBar w psi7b i)
                rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
          · rcases i with i | i
            · rfl
            · change x (cleanKStaticOmega2PIndex g rRows v deltaTail omega1
                    omega2 gamma gammaBar w psi7b i) +
                    (x (cleanKStaticOmega2PIndex g rRows v deltaTail omega1
                        omega2 gamma gammaBar w psi7b i) +
                      x (cleanKStaticOmega2QIndex g rRows v deltaTail omega1
                        omega2 gamma gammaBar w psi7b i)) =
                  x (cleanKStaticOmega2QIndex g rRows v deltaTail omega1 omega2
                    gamma gammaBar w psi7b i)
              rw [← add_assoc, add_self_eq_zero_of_f2, zero_add]
        · rfl
      · rfl
    · rfl
  · rfl

/-- The simultaneous equation-(30) shear on all three duplicated static
blocks.  All other cleaned-static coordinates are fixed. -/
def cleanKStaticPQShear
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V] :
    (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b → V) ≃
    (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b → V) where
  toFun := cleanKStaticPQShearFun g rRows v deltaTail omega1 omega2 gamma
    gammaBar w psi7b V
  invFun := cleanKStaticPQShearFun g rRows v deltaTail omega1 omega2 gamma
    gammaBar w psi7b V
  left_inv x := cleanKStaticPQShearFun_involutive g rRows v deltaTail omega1
    omega2 gamma gammaBar w psi7b V x
  right_inv x := cleanKStaticPQShearFun_involutive g rRows v deltaTail omega1
    omega2 gamma gammaBar w psi7b V x

/-- Static assignment left after the matched row-three P contributions cancel:
the three P copies are zeroed, the Q copies and all other coordinates are
unchanged. -/
def cleanKStaticPrivateQCollapse
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [Zero V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) :
    CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b → V
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inl (Sum.inr (Sum.inl _))))))) => 0
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inr (Sum.inl _)))))) => 0
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl
      (Sum.inr (Sum.inl _))))) => 0
  | coord => x coord

@[simp] theorem cleanKStaticPrivateQCollapse_privateP
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [Zero V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    cleanKStaticPrivateQCollapse g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b V x
        (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) = 0 := by
  rcases slot with (i | i) | i <;> rfl

@[simp] theorem cleanKStaticPrivateQCollapse_privateQ
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [Zero V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V)
    (slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2) :
    cleanKStaticPrivateQCollapse g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b V x
        (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
      x (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b slot) := by
  rcases slot with (i | i) | i <;> rfl

@[simp] theorem cleanKStaticPQShear_deltaTailP
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) (i : Fin deltaTail) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V x
        (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) =
      x (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i) := rfl

@[simp] theorem cleanKStaticPQShear_deltaTailQ
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) (i : Fin deltaTail) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V x
        (cleanKStaticDeltaTailQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) =
      x (cleanKStaticDeltaTailPIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) +
        x (cleanKStaticDeltaTailQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) := rfl

@[simp] theorem cleanKStaticPQShear_omega1P
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) (i : Fin omega1) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V x
        (cleanKStaticOmega1PIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) =
      x (cleanKStaticOmega1PIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i) := rfl

@[simp] theorem cleanKStaticPQShear_omega1Q
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) (i : Fin omega1) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V x
        (cleanKStaticOmega1QIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) =
      x (cleanKStaticOmega1PIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) +
        x (cleanKStaticOmega1QIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) := rfl

@[simp] theorem cleanKStaticPQShear_omega2P
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) (i : Fin omega2) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V x
        (cleanKStaticOmega2PIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) =
      x (cleanKStaticOmega2PIndex g rRows v deltaTail omega1 omega2 gamma
        gammaBar w psi7b i) := rfl

@[simp] theorem cleanKStaticPQShear_omega2Q
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) (i : Fin omega2) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V x
        (cleanKStaticOmega2QIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) =
      x (cleanKStaticOmega2PIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) +
        x (cleanKStaticOmega2QIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b i) := rfl

/-- The simultaneous shear changes only the three named Q-copy families. -/
theorem cleanKStaticPQShear_eq_self_or_privateQ
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V)
    (coord : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b) :
    cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
        psi7b V x coord = x coord ∨
      ∃ slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2,
        coord = cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2
          gamma gammaBar w psi7b slot := by
  rcases coord with coord | i
  · rcases coord with coord | i
    · rcases coord with coord | i
      · rcases coord with coord | i
        · rcases coord with coord | i
          · rcases coord with coord | i
            · rcases coord with coord | i
              · rcases coord with i | i
                · exact Or.inl rfl
                · exact Or.inl rfl
              · rcases i with i | i
                · exact Or.inl rfl
                · exact Or.inr ⟨Sum.inl (Sum.inl i), rfl⟩
            · rcases i with i | i
              · exact Or.inl rfl
              · exact Or.inr ⟨Sum.inl (Sum.inr i), rfl⟩
          · rcases i with i | i
            · exact Or.inl rfl
            · exact Or.inr ⟨Sum.inr i, rfl⟩
        · exact Or.inl rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

/-- With matched P/Q coefficients on the three private blocks, the complete
static linear combination after the shear is the Q-collapsed combination. -/
theorem sum_smul_cleanKStaticPQShear_eq_privateQCollapse
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    (V : Type v) [AddCommGroup V] [Module F2 V]
    (coeff : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → F2)
    (x : CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V)
    (hcoeff : ∀ slot : CleanKStaticPrivatePQIndex deltaTail omega1 omega2,
      coeff (cleanKStaticPrivatePIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot) =
        coeff (cleanKStaticPrivateQIndex g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b slot)) :
    ∑ coord, coeff coord •
        cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
          psi7b V x coord =
      ∑ coord, coeff coord •
        cleanKStaticPrivateQCollapse g rRows v deltaTail omega1 omega2 gamma
          gammaBar w psi7b V x coord := by
  classical
  have hdelta := sum_smul_twiceAssignmentShear_eq_sum_q deltaTail (V := V)
    (fun coord => coeff
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr coord))))))))
    (fun coord => x
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr coord))))))))
    (fun i => hcoeff (Sum.inl (Sum.inl i)))
  have homega1 := sum_smul_twiceAssignmentShear_eq_sum_q omega1 (V := V)
    (fun coord => coeff
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr coord)))))))
    (fun coord => x
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr coord)))))))
    (fun i => hcoeff (Sum.inl (Sum.inr i)))
  have homega2 := sum_smul_twiceAssignmentShear_eq_sum_q omega2 (V := V)
    (fun coord => coeff
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr coord))))))
    (fun coord => x
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr coord))))))
    (fun i => hcoeff (Sum.inr i))
  change (∑ coord, coeff coord •
    cleanKStaticPQShearFun g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b V x coord) = _
  rw [Fintype.sum_sum_type] at hdelta homega1 homega2
  simp only [twiceAssignmentShearFun] at hdelta homega1 homega2
  simp only [Fintype.sum_sum_type]
  simp only [cleanKStaticPQShearFun, cleanKStaticPrivateQCollapse]
  rw [hdelta, homega1, homega2]
  simp

/-- The full cleaned-static uniform average is invariant under the simultaneous
three-block shear. -/
theorem avg_comp_cleanKStaticPQShear
    (g rRows v deltaTail omega1 omega2 gamma gammaBar w psi7b : ℕ)
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (f : (CleanKAmbientStaticIndex g rRows v deltaTail omega1 omega2 gamma
      gammaBar w psi7b → V) → ℝ) :
    Probability.avg (fun x => f (cleanKStaticPQShear g rRows v deltaTail omega1 omega2
      gamma gammaBar w psi7b V x)) = Probability.avg f := by
  exact avg_comp_equiv
    (cleanKStaticPQShear g rRows v deltaTail omega1 omega2 gamma gammaBar w
      psi7b V) f

end

end Grassmann.Pseudorandom
