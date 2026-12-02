import Invariance.Mossel.EfronStein.Mask

/-!
# Masked finite-prefix Efron-Stein subset support

This file proves the “depends only on the selected coordinates” half of Proposition 2.11 of
Mossel, "Gaussian bounds for noise correlation of functions". Together with
`Invariance.Mossel.EfronStein.Mask` it shows that the tensor Markov operator maps an
Efron-Stein component for a mask (fiber-centered in the selected coordinates, independent of the
others) to a left-endpoint component for the same mask.
-/

namespace Invariance.Mossel

open scoped BigOperators
open Probability

noncomputable section

namespace FiniteProbabilityMass

universe u v

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

/-- A finite probability mass has nonempty support type. -/
theorem nonempty_of_finiteProbabilityMass
    {Ω : Type*} [Fintype Ω] (P : FiniteProbabilityMass Ω) : Nonempty Ω := by
  classical
  by_contra hΩ
  have huniv : (Finset.univ : Finset Ω) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro ω _hω
    exact hΩ ⟨ω⟩
  have hsum : (∑ ω : Ω, P.weight ω) = 0 := by
    simp [huniv]
  have hzero_one : (0 : ℝ) = 1 := by
    rw [← P.total, hsum]
  norm_num at hzero_one

/-- The finite Markov operator sends constant functions to constants. -/
theorem markovRightToLeft_const_real_of_leftFullSupport
    (P : FiniteProbabilityMass (X × Y))
    (hleft : LeftFullSupport P) (c : ℝ) :
    markovRightToLeft P (fun _ : Y => c) = fun _ : X => c := by
  funext x
  unfold markovRightToLeft
  have hnum :
      (∑ y : Y, P.weight (x, y) * c) = (marginalLeft P).weight x * c := by
    unfold marginalLeft
    rw [Finset.sum_mul]
  rw [hnum]
  field_simp [hleft x]

theorem markovRightToLeft_congr_right
    (P : FiniteProbabilityMass (X × Y)) {g h : Y → ℝ}
    (hgh : ∀ y : Y, g y = h y) :
    markovRightToLeft P g = markovRightToLeft P h := by
  funext x
  unfold markovRightToLeft
  congr 1
  refine Finset.sum_congr rfl ?_
  intro y _hy
  rw [hgh y]

/-- If the right observable is constant, its Markov image is constant. -/
theorem markovRightToLeft_constant_of_dependsOn_none
    (P : FiniteProbabilityMass (X × Y))
    (hleft : LeftFullSupport P) (H : Y → ℝ)
    (hH : ∀ y y' : Y, H y = H y') :
    ∀ x x' : X, markovRightToLeft P H x = markovRightToLeft P H x' := by
  classical
  let y0 : Y := Classical.choice (nonempty_of_finiteProbabilityMass (marginalRight P))
  have hconst : H = fun _ : Y => H y0 := by
    funext y
    exact hH y y0
  rw [hconst]
  simp [markovRightToLeft_const_real_of_leftFullSupport P hleft (H y0)]

theorem partialMarkovFst_fst_independent
    {Z : Type*} [Fintype Z]
    (P : FiniteProbabilityMass (X × Y)) (hleft : LeftFullSupport P)
    (H : Y × Z → ℝ)
    (hH : ∀ y y' : Y, ∀ z : Z, H (y, z) = H (y', z)) :
    ∀ x x' : X, ∀ z : Z,
      partialMarkovFst P H (x, z) = partialMarkovFst P H (x', z) := by
  intro x x' z
  exact markovRightToLeft_constant_of_dependsOn_none
    P hleft (fun y : Y => H (y, z)) (fun y y' => hH y y' z) x x'

/--
`tensorPrefixDependsOn active H` means `H` ignores every coordinate whose mask
entry is `false`.
-/
def tensorPrefixDependsOn :
    (n : ℕ) →
      NonemptyTensorPowerType Bool n →
        (NonemptyTensorPowerType Y n → ℝ) → Prop
  | 0, false, H => ∀ y y' : Y, H y = H y'
  | 0, true, _H => True
  | n + 1, active, H =>
      (match active.1 with
       | false =>
          ∀ y0 y0' : Y, ∀ ytail : NonemptyTensorPowerType Y n,
            H (y0, ytail) = H (y0', ytail)
       | true => True) ∧
      ∀ y0 : Y,
        tensorPrefixDependsOn n active.2
          (fun ytail : NonemptyTensorPowerType Y n => H (y0, ytail))

/--
Left-endpoint analogue of `tensorPrefixDependsOn`.
-/
def tensorPrefixDependsOnLeft :
    (n : ℕ) →
      NonemptyTensorPowerType Bool n →
        (NonemptyTensorPowerType X n → ℝ) → Prop
  | 0, false, F => ∀ x x' : X, F x = F x'
  | 0, true, _F => True
  | n + 1, active, F =>
      (match active.1 with
       | false =>
          ∀ x0 x0' : X, ∀ xtail : NonemptyTensorPowerType X n,
            F (x0, xtail) = F (x0', xtail)
       | true => True) ∧
      ∀ x0 : X,
        tensorPrefixDependsOnLeft n active.2
          (fun xtail : NonemptyTensorPowerType X n => F (x0, xtail))

theorem tensorPrefixDependsOn_markovHead
    (Phead : FiniteProbabilityMass (X × Y)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (H : Y × NonemptyTensorPowerType Y n → ℝ),
      (∀ y0 : Y,
        tensorPrefixDependsOn n active
          (fun ytail : NonemptyTensorPowerType Y n => H (y0, ytail))) →
      ∀ x0 : X,
        tensorPrefixDependsOn n active
          (fun ytail : NonemptyTensorPowerType Y n =>
            markovRightToLeft Phead (fun y0 : Y => H (y0, ytail)) x0)
  | 0, active, H, hdepends, x0 => by
      cases active
      · intro y y'
        apply congrFun
        apply markovRightToLeft_congr_right
        intro y0
        exact hdepends y0 y y'
      · trivial
  | n + 1, active, H, hdepends, x0 => by
      constructor
      · cases hactive : active.1
        · intro y1 y1' ytail
          apply congrFun
          apply markovRightToLeft_congr_right
          intro y0
          have hy0 := hdepends y0
          have hhead :
              ∀ y1 y1' : Y, ∀ ytail : NonemptyTensorPowerType Y n,
                H (y0, (y1, ytail)) = H (y0, (y1', ytail)) := by
            simpa [tensorPrefixDependsOn, hactive] using hy0.1
          exact hhead y1 y1' ytail
        · trivial
      · intro y1
        exact tensorPrefixDependsOn_markovHead
          Phead n active.2
          (fun yz : Y × NonemptyTensorPowerType Y n => H (yz.1, (y1, yz.2)))
          (fun y0 : Y => (hdepends y0).2 y1) x0

/--
Masked finite-prefix “depends only on `S`” preservation from Mossel's
Proposition 2.11.

If a right-endpoint observable ignores every coordinate outside a Boolean mask,
then its tensor Markov image ignores every corresponding left coordinate.
-/
theorem pairTensorPrefixMass_markovRightToLeft_dependsOn
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i)) :
    ∀ (n : ℕ) (active : NonemptyTensorPowerType Bool n)
      (H : NonemptyTensorPowerType Y n → ℝ),
      tensorPrefixDependsOn n active H →
        tensorPrefixDependsOnLeft n active
          (markovRightToLeft (pairTensorPrefixMass P n) H)
  | 0, active, H, hdepends => by
      cases active
      · exact markovRightToLeft_constant_of_dependsOn_none
          (P 0) (hleft 0) H hdepends
      · trivial
  | n + 1, active, H, hdepends => by
      let Ptail : ℕ → FiniteProbabilityMass (X × Y) := fun i : ℕ => P (i + 1)
      let TailMass : FiniteProbabilityMass
          (NonemptyTensorPowerType X n × NonemptyTensorPowerType Y n) :=
        pairTensorPrefixMass Ptail n
      let K : X × NonemptyTensorPowerType Y n → ℝ :=
        fun xy : X × NonemptyTensorPowerType Y n =>
          markovRightToLeft (P 0) (fun y0 : Y => H (y0, xy.2)) xy.1
      have htail_left : LeftFullSupport TailMass :=
        leftFullSupport_pairTensorPrefixMass Ptail
          (fun i : ℕ => hleft (i + 1)) n
      have hmarkov :
          markovRightToLeft (pairTensorPrefixMass P (n + 1)) H =
            fun x : X × NonemptyTensorPowerType X n =>
              markovRightToLeft TailMass (fun ytail => K (x.1, ytail)) x.2 := by
        rw [pairTensorPrefixMass_markovRightToLeft_succ P hleft n H]
        rfl
      constructor
      · cases hactive : active.1
        · intro x0 x0' xtail
          have hK :
              (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) =
                fun ytail : NonemptyTensorPowerType Y n => K (x0', ytail) := by
            funext ytail
            unfold K
            have hhead :
                ∀ y0 y0' : Y, ∀ ytail : NonemptyTensorPowerType Y n,
                  H (y0, ytail) = H (y0', ytail) := by
              simpa [tensorPrefixDependsOn, hactive] using hdepends.1
            exact partialMarkovFst_fst_independent
              (P 0) (hleft 0) H hhead x0 x0' ytail
          rw [hmarkov]
          change
            markovRightToLeft TailMass (fun ytail => K (x0, ytail)) xtail =
              markovRightToLeft TailMass (fun ytail => K (x0', ytail)) xtail
          rw [hK]
        · trivial
      · intro x0
        have hKdepends :
            tensorPrefixDependsOn n active.2
              (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) := by
          exact tensorPrefixDependsOn_markovHead
            (P 0) n active.2
            (fun y : Y × NonemptyTensorPowerType Y n => H (y.1, y.2))
            hdepends.2 x0
        have htail :=
          pairTensorPrefixMass_markovRightToLeft_dependsOn
            Ptail (fun i : ℕ => hleft (i + 1)) n active.2
            (fun ytail : NonemptyTensorPowerType Y n => K (x0, ytail)) hKdepends
        rw [hmarkov]
        exact htail

/--
A masked finite-prefix Efron-Stein component: it depends only on active
coordinates and is fiber-centered in every active coordinate.
-/
structure TensorPrefixEfronSteinComponent
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    (H : NonemptyTensorPowerType Y n → ℝ) : Prop where
  dependsOn : tensorPrefixDependsOn n active H
  fiberCentered : tensorPrefixFiberCenteredOn P n active H

/-- Left-endpoint version of `TensorPrefixEfronSteinComponent`. -/
structure TensorPrefixEfronSteinComponentLeft
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    (F : NonemptyTensorPowerType X n → ℝ) : Prop where
  dependsOn : tensorPrefixDependsOnLeft n active F
  fiberCentered : tensorPrefixFiberCenteredOnLeft P n active F

/--
Component preservation from Mossel's Proposition 2.11: the tensor Markov operator maps a
right-endpoint Efron-Stein component for a mask to a left-endpoint component for the same mask.
-/
theorem pairTensorPrefixMass_markovRightToLeft_subsetComponent
    (P : ℕ → FiniteProbabilityMass (X × Y))
    (hleft : ∀ i : ℕ, LeftFullSupport (P i))
    (n : ℕ) (active : NonemptyTensorPowerType Bool n)
    (H : NonemptyTensorPowerType Y n → ℝ)
    (hH : TensorPrefixEfronSteinComponent P n active H) :
    TensorPrefixEfronSteinComponentLeft P n active
      (markovRightToLeft (pairTensorPrefixMass P n) H) where
  dependsOn :=
    pairTensorPrefixMass_markovRightToLeft_dependsOn
      P hleft n active H hH.dependsOn
  fiberCentered :=
    pairTensorPrefixMass_markovRightToLeft_fiberCenteredOn
      P hleft n active H hH.fiberCentered

end FiniteProbabilityMass

end

end Invariance.Mossel
