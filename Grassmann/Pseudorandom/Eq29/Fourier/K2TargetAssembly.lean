import Grassmann.Pseudorandom.Eq30.SourceRoles

/-!
# Splitting the cleaned `K` variables along the `K2` image

For equation (29) of Khot–Minzer–Safra (ECCC TR18-006, Section 7), the injective coordinate map
`eq29ClearedK2Target` sends the `K2` source coordinates into the cleaned `K` variables
`CleanKVariableIndex`. This file identifies the `K2` source coordinates with the image of this
map, and splits a function on the cleaned `K` variables into its values on the image and on
the complement (`eq29ClearedK2TargetSplitEquiv`).
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Fourier.NormalForm

universe v

/-- A cleaned `K` variable `x` lies in the image of the `K2` coordinate map
`eq29ClearedK2Target`. -/
def eq29ClearedK2TargetInRange
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (x :
      CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) : Prop :=
  x ∈ Set.range
    (eq29ClearedK2Target
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
      (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1))

/-- Membership in the `K2` image is decided classically. -/
noncomputable instance eq29ClearedK2TargetInRangeDecidablePred
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    DecidablePred
      (eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1) :=
  Classical.decPred _

/-- The image of the `K2` coordinate map in the cleaned `K` variables. -/
abbrev eq29ClearedK2TargetRange
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  {x :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 //
    eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a d0Right delta1 x}

/-- The cleaned `K` variables outside the image of the `K2` coordinate map. -/
abbrev eq29ClearedK2TargetComplement
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :=
  {x :
    CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
      delta1 //
    ¬ eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4 phi5
      phi6 psi7a d0Right delta1 x}

/-- The `K2` source coordinates are in bijection with their image under `eq29ClearedK2Target`. -/
noncomputable def eq29ClearedK2TargetRangeEquiv
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1 ≃
      eq29ClearedK2TargetRange sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 :=
  Equiv.ofInjective
    (eq29ClearedK2Target
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
      (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1))
    (eq29ClearedK2Target_injective sigma1 sigma2 sigma3 sigma4
      phi5 phi6 psi7a d0Right delta1)

@[simp] theorem eq29ClearedK2TargetRangeEquiv_apply_coe
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (k : Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1) :
    ((eq29ClearedK2TargetRangeEquiv sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 k :
      eq29ClearedK2TargetRange sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1).1) =
      eq29ClearedK2Target
        (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
        (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
        (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) k := by
  rfl

/-- The function on the cleaned `K` variables that takes the values `selected` on the `K2`
image (through `eq29ClearedK2Target`) and the values `complement` on its complement. -/
def eq29ClearedK2TargetAssemble
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      HVertex
        (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1) V)
    (complement :
      HVertex
        (eq29ClearedK2TargetComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V) :
    HVertex
      (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right
        delta1) V :=
  fun x =>
    Sum.elim
      (fun y :
          eq29ClearedK2TargetRange sigma1 sigma2 sigma3 sigma4 phi5
            phi6 psi7a d0Right delta1 =>
        selected ((eq29ClearedK2TargetRangeEquiv sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7a d0Right delta1).symm y))
      complement
      ((Equiv.sumCompl
        (eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1)).symm x)

/-- On the `K2` image, `eq29ClearedK2TargetAssemble` takes the `selected` values. -/
theorem eq29ClearedK2TargetAssemble_apply_target
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ)
    (selected :
      HVertex
        (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1) V)
    (complement :
      HVertex
        (eq29ClearedK2TargetComplement sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1) V)
    (k : Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1) :
    eq29ClearedK2TargetAssemble sigma1 sigma2 sigma3 sigma4 phi5 phi6
        psi7a d0Right delta1 selected complement
        (eq29ClearedK2Target
          (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
          (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
          (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) k) =
      selected k := by
  classical
  unfold eq29ClearedK2TargetAssemble
  let target :=
    eq29ClearedK2Target
      (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
      (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
      (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1) k
  have hmem :
      eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4 phi5
        phi6 psi7a d0Right delta1 target := by
    exact ⟨k, rfl⟩
  have htarget :
      (⟨target, hmem⟩ :
        eq29ClearedK2TargetRange sigma1 sigma2 sigma3 sigma4 phi5
          phi6 psi7a d0Right delta1) =
        eq29ClearedK2TargetRangeEquiv sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 k := by
    apply Subtype.ext
    simp [target]
  simp [target, Equiv.sumCompl_symm_apply_of_pos hmem, htarget]

/-- A function on the cleaned `K` variables is equivalently a pair: its values on the `K2`
image (read through `eq29ClearedK2Target`) and its values on the complement. The inverse is
`eq29ClearedK2TargetAssemble`. -/
noncomputable def eq29ClearedK2TargetSplitEquiv
    {V : Type v}
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    HVertex
        (CleanKVariableIndex sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
          d0Right delta1) V ≃
      HVertex
          (Eq29.ClearedK2Index sigma1 sigma3 phi5 psi7a d0Right delta1) V ×
        HVertex
          (eq29ClearedK2TargetComplement sigma1 sigma2 sigma3 sigma4
            phi5 phi6 psi7a d0Right delta1) V where
  toFun target :=
    (fun k => target (eq29ClearedK2Target
      (sigma2 := sigma2) (sigma4 := sigma4) (phi6 := phi6) k),
    fun complement => target complement.1)
  invFun pair :=
    eq29ClearedK2TargetAssemble sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7a d0Right delta1 pair.1 pair.2
  left_inv target := by
    funext x
    by_cases hx : eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4
        phi5 phi6 psi7a d0Right delta1 x
    · let ranged : eq29ClearedK2TargetRange sigma1 sigma2 sigma3 sigma4
          phi5 phi6 psi7a d0Right delta1 := ⟨x, hx⟩
      have htarget :
          eq29ClearedK2Target
              (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
              (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
              (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
              ((eq29ClearedK2TargetRangeEquiv sigma1 sigma2 sigma3 sigma4
                phi5 phi6 psi7a d0Right delta1).symm ranged) = x := by
        rw [← eq29ClearedK2TargetRangeEquiv_apply_coe]
        rw [Equiv.apply_symm_apply]
      change Sum.elim
          (fun y => target
            (eq29ClearedK2Target
              (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
              (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
              (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
              ((eq29ClearedK2TargetRangeEquiv sigma1 sigma2 sigma3 sigma4
                phi5 phi6 psi7a d0Right delta1).symm y)))
          (fun complement => target complement.1)
          ((Equiv.sumCompl
            (eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1)).symm x) = target x
      rw [Equiv.sumCompl_symm_apply_of_pos hx]
      exact congrArg target htarget
    · change Sum.elim
          (fun y => target
            (eq29ClearedK2Target
              (sigma1 := sigma1) (sigma2 := sigma2) (sigma3 := sigma3)
              (sigma4 := sigma4) (phi5 := phi5) (phi6 := phi6)
              (psi7a := psi7a) (d0Right := d0Right) (delta1 := delta1)
              ((eq29ClearedK2TargetRangeEquiv sigma1 sigma2 sigma3 sigma4
                phi5 phi6 psi7a d0Right delta1).symm y)))
          (fun complement => target complement.1)
          ((Equiv.sumCompl
            (eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1)).symm x) = target x
      rw [Equiv.sumCompl_symm_apply_of_neg hx]
      rfl
  right_inv pair := by
    apply Prod.ext
    · funext k
      exact eq29ClearedK2TargetAssemble_apply_target sigma1 sigma2 sigma3
        sigma4 phi5 phi6 psi7a d0Right delta1 pair.1 pair.2 k
    · funext complement
      change Sum.elim
          (fun y => pair.1
            ((eq29ClearedK2TargetRangeEquiv sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1).symm y))
          pair.2
          ((Equiv.sumCompl
            (eq29ClearedK2TargetInRange sigma1 sigma2 sigma3 sigma4
              phi5 phi6 psi7a d0Right delta1)).symm complement.1) =
        pair.2 complement
      rw [Equiv.sumCompl_symm_apply_of_neg complement.2]
      congr 1

end Grassmann.Pseudorandom
