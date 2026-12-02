import ForMathlib.LinearAlgebra.FiberDifferences
import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Coordinates for the kernel of fiber summation

For a map from a finite type with a chosen section, a family with zero sum on
each fiber is determined freely by its values away from the section.
-/

namespace ForMathlib

variable {R ι β : Type*} [Ring R] [Fintype ι] [DecidableEq β]

/-- Sum the coefficients in each fiber of a finite domain. -/
def fiberSumLinearMap (f : ι → β) : (ι → R) →ₗ[R] (β → R) where
  toFun c b := ∑ i, if f i = b then c i else 0
  map_add' c d := by
    funext b
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : f i = b <;> simp [h]
  map_smul' a c := by
    funext b
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : f i = b <;> simp [h]

theorem mem_ker_fiberSumLinearMap (f : ι → β) (c : ι → R) :
    c ∈ (fiberSumLinearMap (R := R) f).ker ↔
      ∀ b, (∑ i, if f i = b then c i else 0) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h b => congrFun h b, fun h => funext h⟩

variable [DecidableEq ι] (f : ι → β) (rep : β → ι)

/-- The basic difference for a coordinate and its fiber representative is a
zero-sum family. -/
theorem single_sub_single_mem_ker_fiberSumLinearMap
    (hrep : Function.RightInverse rep f) (i : ι) :
    (Pi.single i 1 : ι → R) - Pi.single (rep (f i)) 1 ∈ (fiberSumLinearMap f).ker :=
  (mem_ker_fiberSumLinearMap f _).2
    (fiberSum_single_sub_single_eq_zero f (hrep (f i)).symm)

/-- Restricting a zero-sum family to the coordinates away from the chosen
representatives is a linear equivalence. -/
noncomputable def fiberSumKerEquivNonRepresentative
    (hrep : Function.RightInverse rep f) :
    (fiberSumLinearMap (R := R) f).ker ≃ₗ[R] ({i : ι // i ≠ rep (f i)} → R) := by
  let K := (fiberSumLinearMap (R := R) f).ker
  let restr : K →ₗ[R] ({i : ι // i ≠ rep (f i)} → R) :=
    (LinearMap.funLeft R R Subtype.val).comp K.subtype
  have hrepr (i : ι) (j : {i : ι // i ≠ rep (f i)}) : j.1 ≠ rep (f i) := by
    intro h
    apply j.2
    rwa [(congrArg f h).trans (hrep (f i))]
  refine LinearEquiv.ofBijective restr ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.1
    apply LinearMap.ker_eq_bot'.2
    intro c hc
    apply Subtype.ext
    change (c : ι → R) = 0
    rw [← linearCombination_single_sub_single_of_fiberSums_eq_zero f rep hrep c.1
      ((mem_ker_fiberSumLinearMap f c.1).1 c.2), Fintype.linearCombination_apply]
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i = rep (f i)
    · rw [← hi, sub_self, smul_zero]
    · have hci : c.1 i = 0 := congrFun hc ⟨i, hi⟩
      rw [hci, zero_smul]
  · intro a
    let d (i : {i : ι // i ≠ rep (f i)}) : K :=
      ⟨_, single_sub_single_mem_ker_fiberSumLinearMap f rep hrep i.1⟩
    refine ⟨∑ i, a i • d i, ?_⟩
    funext j
    rw [map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · change a j * ((Pi.single j.1 1 - Pi.single (rep (f j.1)) 1 : ι → R) j.1) = a j
      simp [Pi.sub_apply, hrepr]
    · intro i _ hij
      have hji : j.1 ≠ i.1 := fun h => hij (Subtype.ext h.symm)
      change a i * ((Pi.single i.1 1 - Pi.single (rep (f i.1)) 1 : ι → R) j.1) = 0
      simp [Pi.sub_apply, hji, hrepr]
    · simp

@[simp]
theorem fiberSumKerEquivNonRepresentative_apply
    (hrep : Function.RightInverse rep f)
    (c : (fiberSumLinearMap (R := R) f).ker) (i : {i : ι // i ≠ rep (f i)}) :
    fiberSumKerEquivNonRepresentative f rep hrep c i = c.1 i := rfl

/-- The inverse sends each coordinate vector to the difference with its
fiber representative. -/
@[simp]
theorem coe_fiberSumKerEquivNonRepresentative_symm_single
    (hrep : Function.RightInverse rep f) (i : {i : ι // i ≠ rep (f i)}) :
    ((fiberSumKerEquivNonRepresentative f rep hrep).symm
        (Pi.single i 1 : {i : ι // i ≠ rep (f i)} → R) : ι → R) =
      Pi.single i.1 1 - Pi.single (rep (f i.1)) 1 := by
  let e := fiberSumKerEquivNonRepresentative (R := R) f rep hrep
  let d : (fiberSumLinearMap (R := R) f).ker :=
    ⟨_, single_sub_single_mem_ker_fiberSumLinearMap f rep hrep i.1⟩
  suffices e.symm (Pi.single i 1) = d from congrArg Subtype.val this
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  funext j
  have hrepj : j.1 ≠ rep (f i.1) := by
    intro h
    apply j.2
    rwa [(congrArg f h).trans (hrep (f i.1))]
  change (Pi.single i 1 : {i : ι // i ≠ rep (f i)} → R) j =
    ((Pi.single i.1 1 - Pi.single (rep (f i.1)) 1 : ι → R) j.1)
  simp [Pi.single_apply, Pi.sub_apply, hrepj, Subtype.ext_iff]

end ForMathlib
