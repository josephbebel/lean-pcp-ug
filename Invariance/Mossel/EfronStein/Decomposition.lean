import Invariance.Mossel.EfronStein.Subset

/-!
# Recursive finite-prefix Efron-Stein decomposition

This file constructs the Efron-Stein decomposition of Definition 2.10 of Mossel, "Gaussian
bounds for noise correlation of functions", on right-associated finite tensor prefixes. The
component indexed by a Boolean mask is defined by the recursive conditional-expectation split:
average in the head coordinate when the head mask entry is inactive, and take the head residual
when it is active.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- Sum over `Bool`, expanded in the order used by the recursive masks. -/
theorem finset_sum_bool {α : Type*} [AddCommMonoid α] (f : Bool → α) :
    (∑ b : Bool, f b) = f false + f true := by
  classical
  rw [show (Finset.univ : Finset Bool) = ({false, true} : Finset Bool) by
    ext b
    cases b <;> simp]
  simp

theorem avg_sub_eq
    {Ω : Type*} [Fintype Ω] (P : FiniteProbabilityMass Ω)
    (f g : Ω → ℝ) :
    P.avg (fun ω : Ω => f ω - g ω) = P.avg f - P.avg g := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ ω : Ω, P.weight ω * (f ω - g ω))
        =
      ∑ ω : Ω, (P.weight ω * f ω - P.weight ω * g ω) := by
        refine Finset.sum_congr rfl ?_
        intro ω _hω
        ring
    _ =
      (∑ ω : Ω, P.weight ω * f ω) -
        ∑ ω : Ω, P.weight ω * g ω := by
        rw [Finset.sum_sub_distrib]

theorem avg_avg_comm
    {A B : Type*} [Fintype A] [Fintype B]
    (P : FiniteProbabilityMass A) (Q : FiniteProbabilityMass B)
    (F : A → B → ℝ) :
    P.avg (fun a : A => Q.avg (fun b : B => F a b)) =
      Q.avg (fun b : B => P.avg (fun a : A => F a b)) := by
  unfold Probability.FiniteProbabilityMass.avg
  calc
    (∑ a : A, P.weight a * ∑ b : B, Q.weight b * F a b)
        =
      ∑ a : A, ∑ b : B, P.weight a * (Q.weight b * F a b) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        rw [Finset.mul_sum]
    _ =
      ∑ a : A, ∑ b : B, Q.weight b * (P.weight a * F a b) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        refine Finset.sum_congr rfl ?_
        intro b _hb
        ring
    _ =
      ∑ b : B, ∑ a : A, Q.weight b * (P.weight a * F a b) := by
        rw [Finset.sum_comm]
    _ =
      ∑ b : B, Q.weight b * ∑ a : A, P.weight a * F a b := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        rw [Finset.mul_sum]

/-- Conditional expectation in the head right-coordinate of a tensor prefix. -/
def tensorPrefixHeadAverage
    (Phead : FiniteProbabilityMass (X × Y))
    {n : ℕ} (H : Y × NonemptyTensorPowerType Y n → ℝ)
    (ytail : NonemptyTensorPowerType Y n) : ℝ :=
  (marginalRight Phead).avg fun y0 : Y => H (y0, ytail)

/-- Head residual after subtracting the head conditional expectation. -/
def tensorPrefixHeadResidual
    (Phead : FiniteProbabilityMass (X × Y))
    {n : ℕ} (H : Y × NonemptyTensorPowerType Y n → ℝ)
    (y : Y × NonemptyTensorPowerType Y n) : ℝ :=
  H y - tensorPrefixHeadAverage Phead H y.2

theorem tensorPrefixHeadAverage_avg_comm
    {Z : Type*} [Fintype Z]
    (Q : FiniteProbabilityMass Z)
    (Phead : FiniteProbabilityMass (X × Y))
    {n : ℕ} (G : Z → Y × NonemptyTensorPowerType Y n → ℝ) :
    tensorPrefixHeadAverage Phead
        (fun y : Y × NonemptyTensorPowerType Y n => Q.avg (fun z : Z => G z y))
      =
    fun ytail : NonemptyTensorPowerType Y n =>
      Q.avg (fun z : Z => tensorPrefixHeadAverage Phead (G z) ytail) := by
  funext ytail
  exact avg_avg_comm (marginalRight Phead) Q (fun y0 z => G z (y0, ytail))

theorem tensorPrefixHeadResidual_avg_comm
    {Z : Type*} [Fintype Z]
    (Q : FiniteProbabilityMass Z)
    (Phead : FiniteProbabilityMass (X × Y))
    {n : ℕ} (G : Z → Y × NonemptyTensorPowerType Y n → ℝ)
    (y0 : Y) :
    (fun ytail : NonemptyTensorPowerType Y n =>
      tensorPrefixHeadResidual Phead
        (fun y : Y × NonemptyTensorPowerType Y n => Q.avg (fun z : Z => G z y))
        (y0, ytail))
      =
    fun ytail : NonemptyTensorPowerType Y n =>
      Q.avg (fun z : Z => tensorPrefixHeadResidual Phead (G z) (y0, ytail)) := by
  funext ytail
  unfold tensorPrefixHeadResidual tensorPrefixHeadAverage
  rw [avg_sub_eq]
  rw [avg_avg_comm Q (marginalRight Phead) (fun z y0 => G z (y0, ytail))]

/--
The recursive finite-prefix Efron-Stein component indexed by a Boolean mask, which realizes the
decomposition of Mossel's Definition 2.10.
-/
def tensorPrefixEfronSteinTerm
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    (n : ℕ) →
      NonemptyTensorPowerType Bool n →
        (NonemptyTensorPowerType Y n → ℝ) →
          NonemptyTensorPowerType Y n → ℝ
  | 0, false, H => fun _y : Y => (marginalRight (P 0)).avg H
  | 0, true, H => fun y : Y => H y - (marginalRight (P 0)).avg H
  | n + 1, active, H =>
      fun y : Y × NonemptyTensorPowerType Y n =>
        match active.1 with
        | false =>
            tensorPrefixEfronSteinTerm (fun i : ℕ => P (i + 1)) n active.2
              (tensorPrefixHeadAverage (P 0) H) y.2
        | true =>
            tensorPrefixEfronSteinTerm (fun i : ℕ => P (i + 1)) n active.2
              (fun ytail : NonemptyTensorPowerType Y n =>
                tensorPrefixHeadResidual (P 0) H (y.1, ytail)) y.2

/--
The recursive Efron-Stein components sum to the original observable: the decomposition identity
of Mossel's Definition 2.10 on finite prefixes.
-/
theorem tensorPrefixEfronSteinTerm_sum
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (H : NonemptyTensorPowerType Y n → ℝ)
      (y : NonemptyTensorPowerType Y n),
      (∑ active : NonemptyTensorPowerType Bool n,
        tensorPrefixEfronSteinTerm P n active H y) = H y
  | 0, H, y => by
      have hsplit :
          (∑ active : NonemptyTensorPowerType Bool 0,
            tensorPrefixEfronSteinTerm P 0 active H y)
            =
          ∑ active : Bool, tensorPrefixEfronSteinTerm P 0 active H y := by
        exact Fintype.sum_equiv (Equiv.refl Bool) _ _ (fun _ => rfl)
      rw [hsplit]
      rw [finset_sum_bool]
      simp [tensorPrefixEfronSteinTerm]
  | n + 1, H, y => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      let A : NonemptyTensorPowerType Y n → ℝ :=
        tensorPrefixHeadAverage (P 0) H
      let R : Y → NonemptyTensorPowerType Y n → ℝ :=
        fun y0 ytail => tensorPrefixHeadResidual (P 0) H (y0, ytail)
      rcases y with ⟨y0, ytail⟩
      have hA :
          (∑ activeTail : NonemptyTensorPowerType Bool n,
            tensorPrefixEfronSteinTerm Ptail n activeTail A ytail) =
            A ytail :=
        tensorPrefixEfronSteinTerm_sum Ptail n A ytail
      have hR :
          (∑ activeTail : NonemptyTensorPowerType Bool n,
            tensorPrefixEfronSteinTerm Ptail n activeTail
              (fun ytail : NonemptyTensorPowerType Y n => R y0 ytail) ytail) =
            R y0 ytail :=
        tensorPrefixEfronSteinTerm_sum Ptail n
          (fun ytail : NonemptyTensorPowerType Y n => R y0 ytail) ytail
      have hR_expanded :
          (∑ activeTail : NonemptyTensorPowerType Bool n,
            tensorPrefixEfronSteinTerm (fun i : ℕ => P (i + 1)) n activeTail
              (fun ytail : NonemptyTensorPowerType Y n =>
                H (y0, ytail) -
                  (marginalRight (P 0)).avg (fun y0 : Y => H (y0, ytail)))
              ytail)
            =
          H (y0, ytail) -
            (marginalRight (P 0)).avg (fun y0 : Y => H (y0, ytail)) := by
        simpa [Ptail, R, tensorPrefixHeadAverage, tensorPrefixHeadResidual,
          Nat.add_comm] using hR
      have hsplit :
          (∑ active : NonemptyTensorPowerType Bool (n + 1),
            tensorPrefixEfronSteinTerm P (n + 1) active H (y0, ytail))
            =
          ∑ active : Bool × NonemptyTensorPowerType Bool n,
            tensorPrefixEfronSteinTerm P (n + 1) active H (y0, ytail) := by
        exact Fintype.sum_equiv
          (Equiv.refl (Bool × NonemptyTensorPowerType Bool n)) _ _ (fun _ => rfl)
      rw [hsplit]
      rw [Fintype.sum_prod_type]
      rw [finset_sum_bool]
      simp [tensorPrefixEfronSteinTerm, Ptail, A, hA,
        tensorPrefixHeadAverage, tensorPrefixHeadResidual]
      rw [hR_expanded]
      ring_nf

/--
Every recursively constructed Efron-Stein component ignores the coordinates
whose mask entries are inactive.  This is the first structural condition in
Mossel's Definition 2.10.
-/
theorem tensorPrefixEfronSteinTerm_dependsOn
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (H : NonemptyTensorPowerType Y n → ℝ),
      tensorPrefixDependsOn n active
        (tensorPrefixEfronSteinTerm P n active H)
  | 0, active, H => by
      cases active
      · intro y y'
        simp [tensorPrefixEfronSteinTerm]
      · trivial
  | n + 1, active, H => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      constructor
      · cases hactive : active.1
        · intro y0 y0' ytail
          simp [tensorPrefixEfronSteinTerm, hactive]
        · trivial
      · intro y0
        cases hactive : active.1
        · simpa [tensorPrefixEfronSteinTerm, hactive, Ptail] using
            tensorPrefixEfronSteinTerm_dependsOn Ptail n active.2
              (tensorPrefixHeadAverage (P 0) H)
        · simpa [tensorPrefixEfronSteinTerm, hactive, Ptail] using
            tensorPrefixEfronSteinTerm_dependsOn Ptail n active.2
              (fun ytail : NonemptyTensorPowerType Y n =>
                tensorPrefixHeadResidual (P 0) H (y0, ytail))

theorem tensorPrefixEfronSteinTerm_zero
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (y : NonemptyTensorPowerType Y n),
      tensorPrefixEfronSteinTerm P n active (fun _ => (0 : ℝ)) y = 0
  | 0, active, y => by
      cases active
      · rw [tensorPrefixEfronSteinTerm]
        exact Probability.FiniteProbabilityMass.avg_const (marginalRight (P 0)) 0
      · rw [tensorPrefixEfronSteinTerm]
        change (0 : ℝ) - (marginalRight (P 0)).avg (fun _ : Y => (0 : ℝ)) = 0
        rw [Probability.FiniteProbabilityMass.avg_const]
        ring
  | n + 1, active, y => by
      rcases y with ⟨y0, ytail⟩
      cases hactive : active.1
      · have hzeroAvg :
            tensorPrefixHeadAverage (P 0)
              (fun _ : Y × NonemptyTensorPowerType Y n => (0 : ℝ))
              =
            fun _ : NonemptyTensorPowerType Y n => (0 : ℝ) := by
          funext ytail
          simp [tensorPrefixHeadAverage, Probability.FiniteProbabilityMass.avg_const]
        rw [tensorPrefixEfronSteinTerm]
        simp [hactive]
        change
          tensorPrefixEfronSteinTerm (fun i : ℕ => P (i + 1)) n active.2
              (tensorPrefixHeadAverage (P 0)
                (fun _ : Y × NonemptyTensorPowerType Y n => (0 : ℝ))) ytail =
            0
        rw [hzeroAvg]
        exact
          tensorPrefixEfronSteinTerm_zero
            (fun i : ℕ => P (i + 1)) n active.2 ytail
      · have hzeroResidual :
            (fun ytail : NonemptyTensorPowerType Y n =>
              tensorPrefixHeadResidual (P 0)
                (fun _ : Y × NonemptyTensorPowerType Y n => (0 : ℝ))
                (y0, ytail))
              =
            fun _ : NonemptyTensorPowerType Y n => (0 : ℝ) := by
          funext ytail
          simp [tensorPrefixHeadResidual, tensorPrefixHeadAverage,
            Probability.FiniteProbabilityMass.avg_const]
        rw [tensorPrefixEfronSteinTerm]
        simp [hactive]
        change
          tensorPrefixEfronSteinTerm (fun i : ℕ => P (i + 1)) n active.2
              (fun ytail : NonemptyTensorPowerType Y n =>
                tensorPrefixHeadResidual (P 0)
                  (fun _ : Y × NonemptyTensorPowerType Y n => (0 : ℝ)) (y0, ytail))
              ytail =
            0
        rw [hzeroResidual]
        exact
          tensorPrefixEfronSteinTerm_zero
            (fun i : ℕ => P (i + 1)) n active.2 ytail

theorem tensorPrefixEfronSteinTerm_avg_comm
    {Z : Type*} [Fintype Z]
    (Q : FiniteProbabilityMass Z)
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (G : Z → NonemptyTensorPowerType Y n → ℝ)
      (y : NonemptyTensorPowerType Y n),
      tensorPrefixEfronSteinTerm P n active
          (fun y : NonemptyTensorPowerType Y n => Q.avg (fun z : Z => G z y)) y
        =
      Q.avg (fun z : Z => tensorPrefixEfronSteinTerm P n active (G z) y)
  | 0, active, G, y => by
      cases active
      · simp [tensorPrefixEfronSteinTerm]
        exact avg_avg_comm (marginalRight (P 0)) Q (fun y z => G z y)
      · simp [tensorPrefixEfronSteinTerm, avg_sub_eq]
        exact avg_avg_comm (marginalRight (P 0)) Q (fun y z => G z y)
  | n + 1, active, G, y => by
      rcases y with ⟨y0, ytail⟩
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      cases hactive : active.1
      · have hhead := tensorPrefixHeadAverage_avg_comm Q (P 0) G
        have hright :
            (fun z : Z =>
              tensorPrefixEfronSteinTerm P (n + 1) active (G z) (y0, ytail))
              =
            fun z : Z =>
              tensorPrefixEfronSteinTerm Ptail n active.2
                (tensorPrefixHeadAverage (P 0)
                  (fun y : Y × NonemptyTensorPowerType Y n => G z y)) ytail := by
          funext z
          simp [tensorPrefixEfronSteinTerm, hactive, Ptail]
        rw [tensorPrefixEfronSteinTerm]
        simp [hactive]
        rw [hright]
        change
          tensorPrefixEfronSteinTerm Ptail n active.2
              (tensorPrefixHeadAverage (P 0)
                (fun y : Y × NonemptyTensorPowerType Y n =>
                  Q.avg (fun z : Z => G z y))) ytail =
            Q.avg (fun z : Z =>
              tensorPrefixEfronSteinTerm Ptail n active.2
                (tensorPrefixHeadAverage (P 0)
                  (fun y : Y × NonemptyTensorPowerType Y n => G z y)) ytail)
        rw [hhead]
        exact
          tensorPrefixEfronSteinTerm_avg_comm Q Ptail n active.2
            (fun z ytail =>
              tensorPrefixHeadAverage (P 0)
                (fun y : Y × NonemptyTensorPowerType Y n => G z y) ytail) ytail
      · have hres := tensorPrefixHeadResidual_avg_comm Q (P 0) G y0
        have hright :
            (fun z : Z =>
              tensorPrefixEfronSteinTerm P (n + 1) active (G z) (y0, ytail))
              =
            fun z : Z =>
              tensorPrefixEfronSteinTerm Ptail n active.2
                (fun ytail : NonemptyTensorPowerType Y n =>
                  tensorPrefixHeadResidual (P 0)
                    (fun y : Y × NonemptyTensorPowerType Y n => G z y)
                    (y0, ytail)) ytail := by
          funext z
          simp [tensorPrefixEfronSteinTerm, hactive, Ptail]
        rw [tensorPrefixEfronSteinTerm]
        simp [hactive]
        rw [hright]
        change
          tensorPrefixEfronSteinTerm Ptail n active.2
              (fun ytail : NonemptyTensorPowerType Y n =>
                tensorPrefixHeadResidual (P 0)
                  (fun y : Y × NonemptyTensorPowerType Y n =>
                    Q.avg (fun z : Z => G z y)) (y0, ytail)) ytail =
            Q.avg (fun z : Z =>
              tensorPrefixEfronSteinTerm Ptail n active.2
                (fun ytail : NonemptyTensorPowerType Y n =>
                  tensorPrefixHeadResidual (P 0)
                    (fun y : Y × NonemptyTensorPowerType Y n => G z y)
                    (y0, ytail)) ytail)
        rw [hres]
        exact
          tensorPrefixEfronSteinTerm_avg_comm Q Ptail n active.2
            (fun z ytail =>
              tensorPrefixHeadResidual (P 0)
                (fun y : Y × NonemptyTensorPowerType Y n => G z y)
                (y0, ytail)) ytail

/--
The recursively constructed Efron-Stein component is fiber-centered in every
active coordinate.  This is the second structural condition in Mossel's
Definition 2.10.
-/
theorem tensorPrefixEfronSteinTerm_fiberCentered
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (H : NonemptyTensorPowerType Y n → ℝ),
      tensorPrefixFiberCenteredOn P n active
        (tensorPrefixEfronSteinTerm P n active H)
  | 0, active, H => by
      cases active
      · trivial
      · simp only [tensorPrefixFiberCenteredOn, tensorPrefixEfronSteinTerm]
        let h : Y → ℝ := fun y => H y
        change (marginalRight (P 0)).avg
          (fun y => h y - (marginalRight (P 0)).avg h) = 0
        rw [avg_sub_eq, Probability.FiniteProbabilityMass.avg_const]
        ring
  | n + 1, active, H => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      constructor
      · cases hactive : active.1
        · trivial
        · intro ytail
          have hcomm :=
            tensorPrefixEfronSteinTerm_avg_comm
              (marginalRight (P 0)) Ptail n active.2
              (fun y0 ytail =>
                tensorPrefixHeadResidual (P 0) H (y0, ytail)) ytail
          have havg_zero :
              (fun ytail : NonemptyTensorPowerType Y n =>
                (marginalRight (P 0)).avg
                  (fun y0 : Y => tensorPrefixHeadResidual (P 0) H (y0, ytail)))
                =
              fun _ : NonemptyTensorPowerType Y n => (0 : ℝ) := by
            funext ytail
            simp [tensorPrefixHeadResidual, tensorPrefixHeadAverage, avg_sub_eq]
            rw [Probability.FiniteProbabilityMass.avg_const]
            ring
          rw [tensorPrefixEfronSteinTerm]
          simp [hactive]
          rw [← hcomm, havg_zero]
          exact tensorPrefixEfronSteinTerm_zero Ptail n active.2 ytail
      · intro y0
        cases hactive : active.1
        · simpa [tensorPrefixEfronSteinTerm, hactive, Ptail] using
            tensorPrefixEfronSteinTerm_fiberCentered Ptail n active.2
              (tensorPrefixHeadAverage (P 0) H)
        · simpa [tensorPrefixEfronSteinTerm, hactive, Ptail] using
            tensorPrefixEfronSteinTerm_fiberCentered Ptail n active.2
              (fun ytail : NonemptyTensorPowerType Y n =>
                tensorPrefixHeadResidual (P 0) H (y0, ytail))

/--
The recursively constructed terms satisfy both structural requirements for an
Efron-Stein component from Mossel's Definition 2.10.
-/
theorem tensorPrefixEfronSteinTerm_component
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    (H : NonemptyTensorPowerType Y n → ℝ) :
    TensorPrefixEfronSteinComponent P n active
      (tensorPrefixEfronSteinTerm P n active H) where
  dependsOn := tensorPrefixEfronSteinTerm_dependsOn P n active H
  fiberCentered := tensorPrefixEfronSteinTerm_fiberCentered P n active H

/--
One-coordinate uniqueness for Mossel's Definition 2.10.

If a constant component and a centered component sum to `H`, then they are exactly the
recursive Efron-Stein average and residual terms. This is the base case of the finite-prefix
uniqueness argument.
-/
theorem tensorPrefixEfronSteinTerm_unique_zero
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (H : Y → ℝ) (G : Bool → Y → ℝ)
    (hcomp : ∀ active : Bool, TensorPrefixEfronSteinComponent P 0 active (G active))
    (hsum : ∀ y : Y, (∑ active : Bool, G active y) = H y) :
    ∀ active : Bool, ∀ y : Y,
      G active y = tensorPrefixEfronSteinTerm P 0 active H y := by
  intro active y
  have hsplit : ∀ y : Y, G false y + G true y = H y := by
    intro y
    rw [← hsum y]
    rw [finset_sum_bool]
  have hfalse_const : ∀ y' : Y, G false y' = G false y := by
    intro y'
    exact (hcomp false).dependsOn y' y
  have hfalse_avg : (marginalRight (P 0)).avg (G false) = G false y := by
    calc
      (marginalRight (P 0)).avg (G false)
          =
        (marginalRight (P 0)).avg (fun _ : Y => G false y) := by
        refine congrArg (marginalRight (P 0)).avg ?_
        funext y'
        exact hfalse_const y'
      _ = G false y := by
          rw [Probability.FiniteProbabilityMass.avg_const]
  have htrue_avg : (marginalRight (P 0)).avg (G true) = 0 :=
    (hcomp true).fiberCentered
  have hfalse_eq : G false y = (marginalRight (P 0)).avg H := by
    calc
      G false y
          =
        (marginalRight (P 0)).avg (G false) := hfalse_avg.symm
      _ =
        (marginalRight (P 0)).avg
          (fun y : Y => G false y + G true y) := by
        rw [Probability.FiniteProbabilityMass.avg_add, htrue_avg]
        ring
      _ = (marginalRight (P 0)).avg H := by
          refine congrArg (marginalRight (P 0)).avg ?_
          funext y'
          exact hsplit y'
  cases active
  · simp [tensorPrefixEfronSteinTerm, hfalse_eq]
  · have htrue_eq : G true y = H y - (marginalRight (P 0)).avg H := by
      have hsum_y := hsplit y
      linarith
    simp [tensorPrefixEfronSteinTerm, htrue_eq]

end FiniteProbabilityMass

end

end Invariance.Mossel
