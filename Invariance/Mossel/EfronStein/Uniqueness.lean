import Invariance.Mossel.EfronStein.Decomposition
import Invariance.Mossel.MIST.Recursive.ProductInfluence

/-!
# Uniqueness of the finite-prefix Efron-Stein decomposition

This file proves the uniqueness part of Definition 2.10 of Mossel, "Gaussian bounds for noise
correlation of functions", for finite tensor prefixes: any family of masked components that
satisfies the Efron-Stein conditions and sums to `H` is the recursively constructed family
`tensorPrefixEfronSteinTerm`.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

omit [Fintype Y] in
theorem tensorPrefixDependsOn_sub
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    {F G : NonemptyTensorPowerType Y n → ℝ}
    (hF : tensorPrefixDependsOn n active F)
    (hG : tensorPrefixDependsOn n active G) :
    tensorPrefixDependsOn n active (fun y => F y - G y) := by
  induction n with
  | zero =>
      cases active
      · intro y y'
        dsimp
        rw [hF y y', hG y y']
      · trivial
  | succ n ih =>
      constructor
      · cases hactive : active.1
        · intro y0 y0' ytail
          have hFhead :
              ∀ y0 y0' : Y, ∀ ytail : NonemptyTensorPowerType Y n,
                F (y0, ytail) = F (y0', ytail) := by
            simpa [tensorPrefixDependsOn, hactive] using hF.1
          have hGhead :
              ∀ y0 y0' : Y, ∀ ytail : NonemptyTensorPowerType Y n,
                G (y0, ytail) = G (y0', ytail) := by
            simpa [tensorPrefixDependsOn, hactive] using hG.1
          dsimp
          rw [hFhead y0 y0' ytail, hGhead y0 y0' ytail]
        · trivial
      · intro y0
        exact ih active.2 (hF.2 y0) (hG.2 y0)

theorem tensorPrefixFiberCenteredOn_sub
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    {F G : NonemptyTensorPowerType Y n → ℝ}
    (hF : tensorPrefixFiberCenteredOn P n active F)
    (hG : tensorPrefixFiberCenteredOn P n active G) :
    tensorPrefixFiberCenteredOn P n active (fun y => F y - G y) := by
  induction n generalizing P with
  | zero =>
      cases active
      · trivial
      · rw [tensorPrefixFiberCenteredOn] at hF hG ⊢
        calc
          ((marginalRight (P 0)).avg fun y => F y - G y)
              =
            (marginalRight (P 0)).avg F - (marginalRight (P 0)).avg G := by
              exact avg_sub_eq (marginalRight (P 0)) F G
          _ = 0 := by
              rw [hF, hG]
              ring
  | succ n ih =>
      constructor
      · cases hactive : active.1
        · trivial
        · intro ytail
          have hFhead :
              ∀ ytail : NonemptyTensorPowerType Y n,
                (marginalRight (P 0)).avg (fun y0 : Y => F (y0, ytail)) = 0 := by
            simpa [tensorPrefixFiberCenteredOn, hactive] using hF.1
          have hGhead :
              ∀ ytail : NonemptyTensorPowerType Y n,
                (marginalRight (P 0)).avg (fun y0 : Y => G (y0, ytail)) = 0 := by
            simpa [tensorPrefixFiberCenteredOn, hactive] using hG.1
          calc
            ((marginalRight (P 0)).avg fun y0 : Y => F (y0, ytail) - G (y0, ytail))
                =
              (marginalRight (P 0)).avg (fun y0 : Y => F (y0, ytail)) -
                (marginalRight (P 0)).avg (fun y0 : Y => G (y0, ytail)) := by
                exact avg_sub_eq (marginalRight (P 0))
                  (fun y0 : Y => F (y0, ytail)) (fun y0 : Y => G (y0, ytail))
            _ = 0 := by
                rw [hFhead ytail, hGhead ytail]
                ring
      · intro y0
        exact ih (fun i : ℕ => P (i + 1)) active.2 (hF.2 y0) (hG.2 y0)

/-- Structural Efron-Stein components are closed under subtraction. -/
theorem TensorPrefixEfronSteinComponent.sub
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    {F G : NonemptyTensorPowerType Y n → ℝ}
    (hF : TensorPrefixEfronSteinComponent P n active F)
    (hG : TensorPrefixEfronSteinComponent P n active G) :
    TensorPrefixEfronSteinComponent P n active (fun y => F y - G y) where
  dependsOn := tensorPrefixDependsOn_sub n active hF.dependsOn hG.dependsOn
  fiberCentered := tensorPrefixFiberCenteredOn_sub P n active hF.fiberCentered hG.fiberCentered

theorem tensorPrefixEfronSteinComponent_zero_of_sum_zero
    (P : ℕ → FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ)
      (G : NonemptyTensorPowerType Bool n → NonemptyTensorPowerType Y n → ℝ),
      (∀ active : NonemptyTensorPowerType Bool n,
        TensorPrefixEfronSteinComponent P n active (G active)) →
      (∀ y : NonemptyTensorPowerType Y n,
        (∑ active : NonemptyTensorPowerType Bool n, G active y) = 0) →
      ∀ active : NonemptyTensorPowerType Bool n,
        ∀ y : NonemptyTensorPowerType Y n, G active y = 0
  | 0, G, hcomp, hsum, active, y => by
      have huniq :=
        tensorPrefixEfronSteinTerm_unique_zero
          P (fun _ : Y => (0 : ℝ)) G hcomp hsum active y
      have hzero :=
        tensorPrefixEfronSteinTerm_zero P 0 active y
      exact huniq.trans hzero
  | n + 1, G, hcomp, hsum, active, y => by
      classical
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      let yBase : Y := Classical.choice
        (nonempty_of_finiteProbabilityMass (marginalRight (P 0)))
      let Gfalse : NonemptyTensorPowerType Bool n → NonemptyTensorPowerType Y n → ℝ :=
        fun activeTail ytail => G (false, activeTail) (yBase, ytail)
      have hcompFalse :
          ∀ activeTail : NonemptyTensorPowerType Bool n,
            TensorPrefixEfronSteinComponent Ptail n activeTail (Gfalse activeTail) := by
        intro activeTail
        constructor
        · have h := (hcomp (false, activeTail)).dependsOn.2 yBase
          simpa [Gfalse, Ptail] using h
        · have h := (hcomp (false, activeTail)).fiberCentered.2 yBase
          simpa [Gfalse, Ptail] using h
      have hfalse_independent :
          ∀ activeTail : NonemptyTensorPowerType Bool n,
            ∀ y0 : Y, ∀ ytail : NonemptyTensorPowerType Y n,
              G (false, activeTail) (y0, ytail) = Gfalse activeTail ytail := by
        intro activeTail y0 ytail
        have hhead :
            ∀ y0 y0' : Y, ∀ ytail : NonemptyTensorPowerType Y n,
              G (false, activeTail) (y0, ytail) =
                G (false, activeTail) (y0', ytail) := by
          simpa [tensorPrefixDependsOn] using (hcomp (false, activeTail)).dependsOn.1
        exact hhead y0 yBase ytail
      have hsumProd :
          ∀ y0 : Y, ∀ ytail : NonemptyTensorPowerType Y n,
            (∑ active : Bool × NonemptyTensorPowerType Bool n,
              G active (y0, ytail)) = 0 := by
        intro y0 ytail
        have hsplit :
            (∑ active : NonemptyTensorPowerType Bool (n + 1),
              G active (y0, ytail))
              =
            ∑ active : Bool × NonemptyTensorPowerType Bool n,
              G active (y0, ytail) := by
          exact Fintype.sum_equiv
            (Equiv.refl (Bool × NonemptyTensorPowerType Bool n)) _ _ (fun _ => rfl)
        rw [← hsplit]
        exact hsum (y0, ytail)
      have hsumFalse :
          ∀ ytail : NonemptyTensorPowerType Y n,
            (∑ activeTail : NonemptyTensorPowerType Bool n,
              Gfalse activeTail ytail) = 0 := by
        intro ytail
        let R := marginalRight (P 0)
        have hfullAvg :
            R.avg
              (fun y0 : Y =>
                ∑ active : Bool × NonemptyTensorPowerType Bool n,
                  G active (y0, ytail)) = 0 := by
          have hfun :
              (fun y0 : Y =>
                ∑ active : Bool × NonemptyTensorPowerType Bool n,
                  G active (y0, ytail))
                =
              fun _ : Y => (0 : ℝ) := by
            funext y0
            exact hsumProd y0 ytail
          rw [hfun, Probability.FiniteProbabilityMass.avg_const]
        have hsplitAvg :
            R.avg
              (fun y0 : Y =>
                ∑ active : Bool × NonemptyTensorPowerType Bool n,
                  G active (y0, ytail))
              =
            R.avg
                (fun y0 : Y =>
                  ∑ activeTail : NonemptyTensorPowerType Bool n,
                    G (false, activeTail) (y0, ytail)) +
              R.avg
                (fun y0 : Y =>
                  ∑ activeTail : NonemptyTensorPowerType Bool n,
                    G (true, activeTail) (y0, ytail)) := by
          have hfun :
              (fun y0 : Y =>
                ∑ active : Bool × NonemptyTensorPowerType Bool n,
                  G active (y0, ytail))
                =
              fun y0 : Y =>
                (∑ activeTail : NonemptyTensorPowerType Bool n,
                  G (false, activeTail) (y0, ytail)) +
                ∑ activeTail : NonemptyTensorPowerType Bool n,
                  G (true, activeTail) (y0, ytail) := by
            funext y0
            rw [Fintype.sum_prod_type]
            rw [finset_sum_bool]
          rw [hfun, Probability.FiniteProbabilityMass.avg_add]
        have hfalseAvg :
            R.avg
                (fun y0 : Y =>
                  ∑ activeTail : NonemptyTensorPowerType Bool n,
                    G (false, activeTail) (y0, ytail))
              =
            ∑ activeTail : NonemptyTensorPowerType Bool n,
              Gfalse activeTail ytail := by
          have hfun :
              (fun y0 : Y =>
                ∑ activeTail : NonemptyTensorPowerType Bool n,
                  G (false, activeTail) (y0, ytail))
                =
              fun _ : Y =>
                ∑ activeTail : NonemptyTensorPowerType Bool n,
                  Gfalse activeTail ytail := by
            funext y0
            refine Finset.sum_congr rfl ?_
            intro activeTail _h
            exact hfalse_independent activeTail y0 ytail
          rw [hfun, Probability.FiniteProbabilityMass.avg_const]
        have htrueAvg :
            R.avg
                (fun y0 : Y =>
                  ∑ activeTail : NonemptyTensorPowerType Bool n,
                    G (true, activeTail) (y0, ytail))
              =
            0 := by
          rw [avg_sum]
          have hzeroEach :
              (fun activeTail : NonemptyTensorPowerType Bool n =>
                R.avg (fun y0 : Y => G (true, activeTail) (y0, ytail)))
                =
              fun _ : NonemptyTensorPowerType Bool n => (0 : ℝ) := by
            funext activeTail
            have hhead :
                ∀ ytail : NonemptyTensorPowerType Y n,
                  R.avg (fun y0 : Y => G (true, activeTail) (y0, ytail)) = 0 := by
              simpa [tensorPrefixFiberCenteredOn, R] using
                (hcomp (true, activeTail)).fiberCentered.1
            exact hhead ytail
          rw [hzeroEach]
          simp
        rw [hsplitAvg, hfalseAvg, htrueAvg] at hfullAvg
        linarith
      have hzeroFalse :=
        tensorPrefixEfronSteinComponent_zero_of_sum_zero
          Ptail n Gfalse hcompFalse hsumFalse
      rcases y with ⟨y0, ytail⟩
      cases hactive : active.1
      · have hfalse : G active (y0, ytail) = Gfalse active.2 ytail := by
          rcases active with ⟨b, activeTail⟩
          simp only at hactive
          subst b
          simpa [Gfalse] using hfalse_independent activeTail y0 ytail
        rw [hfalse]
        exact hzeroFalse active.2 ytail
      · let Gtrue : NonemptyTensorPowerType Bool n → NonemptyTensorPowerType Y n → ℝ :=
          fun activeTail ytail => G (true, activeTail) (y0, ytail)
        have hcompTrue :
            ∀ activeTail : NonemptyTensorPowerType Bool n,
              TensorPrefixEfronSteinComponent Ptail n activeTail (Gtrue activeTail) := by
          intro activeTail
          constructor
          · have h := (hcomp (true, activeTail)).dependsOn.2 y0
            simpa [Gtrue, Ptail] using h
          · have h := (hcomp (true, activeTail)).fiberCentered.2 y0
            simpa [Gtrue, Ptail] using h
        have hsumTrue :
            ∀ ytail : NonemptyTensorPowerType Y n,
              (∑ activeTail : NonemptyTensorPowerType Bool n,
                Gtrue activeTail ytail) = 0 := by
          intro ytail
          have hprod := hsumProd y0 ytail
          rw [Fintype.sum_prod_type, finset_sum_bool] at hprod
          have hfalseSum :
              (∑ activeTail : NonemptyTensorPowerType Bool n,
                G (false, activeTail) (y0, ytail)) = 0 := by
            calc
              (∑ activeTail : NonemptyTensorPowerType Bool n,
                G (false, activeTail) (y0, ytail))
                  =
                ∑ activeTail : NonemptyTensorPowerType Bool n,
                  Gfalse activeTail ytail := by
                  refine Finset.sum_congr rfl ?_
                  intro activeTail _h
                  exact hfalse_independent activeTail y0 ytail
              _ = 0 := hsumFalse ytail
          change
            (∑ activeTail : NonemptyTensorPowerType Bool n,
              G (true, activeTail) (y0, ytail)) = 0
          linarith
        have hzeroTrue :=
          tensorPrefixEfronSteinComponent_zero_of_sum_zero
            Ptail n Gtrue hcompTrue hsumTrue
        rcases active with ⟨b, activeTail⟩
        simp only at hactive
        subst b
        exact hzeroTrue activeTail ytail

/--
Recursive uniqueness of the finite-prefix Efron-Stein decomposition from
Mossel's Definition 2.10.

Any family of masked components satisfying the same “depends only on active
coordinates” and fiber-centering conditions and summing pointwise to `H` is
the recursively constructed family `tensorPrefixEfronSteinTerm`.
-/
theorem tensorPrefixEfronSteinTerm_unique
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (n : ℕ) (H : NonemptyTensorPowerType Y n → ℝ)
    (G : NonemptyTensorPowerType Bool n → NonemptyTensorPowerType Y n → ℝ)
    (hcomp : ∀ active : NonemptyTensorPowerType Bool n,
      TensorPrefixEfronSteinComponent P n active (G active))
    (hsum : ∀ y : NonemptyTensorPowerType Y n,
      (∑ active : NonemptyTensorPowerType Bool n, G active y) = H y) :
    ∀ active : NonemptyTensorPowerType Bool n,
      ∀ y : NonemptyTensorPowerType Y n,
        G active y = tensorPrefixEfronSteinTerm P n active H y := by
  let D :
      NonemptyTensorPowerType Bool n → NonemptyTensorPowerType Y n → ℝ :=
    fun active y => G active y - tensorPrefixEfronSteinTerm P n active H y
  have hcompD :
      ∀ active : NonemptyTensorPowerType Bool n,
        TensorPrefixEfronSteinComponent P n active (D active) := by
    intro active
    exact TensorPrefixEfronSteinComponent.sub P n active
      (hcomp active) (tensorPrefixEfronSteinTerm_component P n active H)
  have hsumD :
      ∀ y : NonemptyTensorPowerType Y n,
        (∑ active : NonemptyTensorPowerType Bool n, D active y) = 0 := by
    intro y
    calc
      (∑ active : NonemptyTensorPowerType Bool n, D active y)
          =
        (∑ active : NonemptyTensorPowerType Bool n, G active y) -
          ∑ active : NonemptyTensorPowerType Bool n,
            tensorPrefixEfronSteinTerm P n active H y := by
          simp [D, Finset.sum_sub_distrib]
      _ = H y - H y := by
          rw [hsum y, tensorPrefixEfronSteinTerm_sum P n H y]
      _ = 0 := by ring
  have hzeroD :=
    tensorPrefixEfronSteinComponent_zero_of_sum_zero P n D hcompD hsumD
  intro active y
  have hD := hzeroD active y
  dsimp [D] at hD
  linarith

end FiniteProbabilityMass

end

end Invariance.Mossel
