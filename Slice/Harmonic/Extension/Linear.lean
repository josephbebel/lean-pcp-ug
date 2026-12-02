import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.Extension.Basic
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Slice.Harmonic.Polynomial.Restrict
import Slice.Fourier
import Boolean.Polynomial.Basic

/-!
# Linearity of the harmonic extension

`toMultilinearPoly` and `harmonicExtension` are linear, degree bounds are preserved by sums and
scalar multiples, and for `r ≤ n` `harmonicExtension` is a linear map
`harmonicExtensionLinearMap` from slice functions to cube functions, injective for `0 < r < n`.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice
open Boolean

open scoped BigOperators

noncomputable section

variable {n r : ℕ}

/-! ### Auxiliary lemmas -/

/-- Functions that agree on `{0,1}^n` have the same multilinear polynomial representation:
`toMultilinearPoly F` depends only on the values of `F` on Boolean points (Möbius inversion). -/
lemma toMultilinearPoly_eq_of_agree_on_bool {F G : (Fin n → ℝ) → ℝ}
    (hF : ∀ x : Fin n → Bool, F (fun i => if x i then 1 else 0) = G (fun i => if x i then 1 else 0)) :
    toMultilinearPoly F = toMultilinearPoly G := by
  ext S
  simp only [toMultilinearPoly_coeff]
  refine Finset.sum_congr rfl fun T _ => ?_
  congr 1
  -- The indicator vector for T matches the Boolean vector (decide (i ∈ T))
  have heq : indicatorVec T = fun i => if (decide (i ∈ T)) then (1 : ℝ) else 0 := by
    ext i
    simp [indicatorVec]
  rw [heq]
  exact hF (fun i => decide (i ∈ T))

/-! ### Linearity of toMultilinearPoly -/

/-- toMultilinearPoly distributes over function addition. -/
lemma toMultilinearPoly_add {n : ℕ} (F G : (Fin n → ℝ) → ℝ) :
    toMultilinearPoly (F + G) = toMultilinearPoly F + toMultilinearPoly G := by
  ext S
  -- coefficientwise, addition is pointwise and distributes through the defining sum
  simp [toMultilinearPoly_coeff, coeff_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- toMultilinearPoly distributes over scalar multiplication. -/
lemma toMultilinearPoly_smul {n : ℕ} (c : ℝ) (F : (Fin n → ℝ) → ℝ) :
    toMultilinearPoly (c • F) = c • toMultilinearPoly F := by
  ext S
  simp [toMultilinearPoly_coeff, coeff_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- toMultilinearPoly of zero function is zero polynomial. -/
lemma toMultilinearPoly_zero {n : ℕ} :
    toMultilinearPoly (0 : (Fin n → ℝ) → ℝ) = 0 := by
  ext S
  simp [toMultilinearPoly_coeff, coeff_zero]

/-- toMultilinearPoly distributes over finite sums. -/
lemma toMultilinearPoly_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℝ) → ℝ) :
    toMultilinearPoly (∑ i ∈ s, F i) = ∑ i ∈ s, toMultilinearPoly (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact toMultilinearPoly_zero
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    rw [toMultilinearPoly_add, ih]

/-! ### Degree bounds for sums -/

/-- Sum of two degree-bounded polynomials is degree-bounded. -/
lemma hasDegreeAtMost_add {n d : ℕ} (p q : MultilinearPoly n)
    (hp : p.hasDegreeAtMost d) (hq : q.hasDegreeAtMost d) :
    (p + q).hasDegreeAtMost d := by
  intro S hS
  simp only [coeff_add]
  rw [hp S hS, hq S hS]
  ring

/-- Scalar multiple of a degree-bounded polynomial is degree-bounded. -/
lemma hasDegreeAtMost_smul {n d : ℕ} (c : ℝ) (p : MultilinearPoly n)
    (hp : p.hasDegreeAtMost d) :
    (c • p).hasDegreeAtMost d := by
  intro S hS
  simp only [coeff_smul]
  rw [hp S hS]
  ring

/-- Finite sum of degree-bounded polynomials is degree-bounded. -/
lemma hasDegreeAtMost_sum {n d : ℕ} {ι : Type*} (s : Finset ι)
    (p : ι → MultilinearPoly n) (hp : ∀ i ∈ s, (p i).hasDegreeAtMost d) :
    (∑ i ∈ s, p i).hasDegreeAtMost d := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro S hS
    simp only [Finset.sum_empty, coeff_zero]
  | insert a s' ha ih =>
    rw [Finset.sum_insert ha]
    apply hasDegreeAtMost_add
    · exact hp a (Finset.mem_insert_self a s')
    · exact ih (fun i hi => hp i (Finset.mem_insert_of_mem hi))

/-- A polynomial with all zero coefficients for |S| > d has degree at most d (the definition of
`hasDegreeAtMost`). -/
lemma hasDegreeAtMost_of_coeff_zero {n d : ℕ} (p : MultilinearPoly n)
    (h : ∀ S : Finset (Fin n), d < S.card → p.coeff S = 0) :
    p.hasDegreeAtMost d := h

/-! ### Linearity of harmonicExtension -/

/-- The sum of two harmonic extensions is a harmonic extension of the sum: each of the four
conditions of `IsHarmonicExtension` is preserved by addition. -/
lemma isHarmonicExtension_add {f g : Slice n r → ℝ}
    {F G : (Fin n → ℝ) → ℝ}
    (hF : IsHarmonicExtension f F) (hG : IsHarmonicExtension g G) :
    IsHarmonicExtension (f + g) (F + G) where
  agree_on_slice := fun S => by
    simp only [Pi.add_apply]
    rw [hF.agree_on_slice S, hG.agree_on_slice S]
  multilinear := fun i x t => by
    simp only [Pi.add_apply]
    rw [hF.multilinear i x t, hG.multilinear i x t]
    ring
  harmonic := fun x => by
    simp only [Pi.add_apply]
    have hFh := hF.harmonic x
    have hGh := hG.harmonic x
    calc ∑ i : Fin n, ((F + G) (Function.update x i 1) - (F + G) (Function.update x i 0))
        = ∑ i : Fin n, ((F (Function.update x i 1) + G (Function.update x i 1)) -
                        (F (Function.update x i 0) + G (Function.update x i 0))) := rfl
      _ = ∑ i : Fin n, ((F (Function.update x i 1) - F (Function.update x i 0)) +
                        (G (Function.update x i 1) - G (Function.update x i 0))) := by
          congr 1; ext i; ring
      _ = (∑ i : Fin n, (F (Function.update x i 1) - F (Function.update x i 0))) +
          (∑ i : Fin n, (G (Function.update x i 1) - G (Function.update x i 0))) := Finset.sum_add_distrib
      _ = 0 + 0 := by rw [hFh, hGh]
      _ = 0 := by ring
  degree_le := by
    obtain ⟨pF, hpF_deg, hpF_eval⟩ := hF.degree_le
    obtain ⟨pG, hpG_deg, hpG_eval⟩ := hG.degree_le
    -- The sum polynomial pF + pG represents F + G
    refine ⟨pF + pG, ?_, ?_⟩
    · -- degree bound
      intro S hS
      simp only [coeff_add]
      rw [hpF_deg S hS, hpG_deg S hS]
      ring
    · -- evaluation
      intro x
      simp only [eval_add, Pi.add_apply]
      rw [hpF_eval x, hpG_eval x]

/-- Scalar multiplication preserves harmonic extension property. -/
lemma isHarmonicExtension_smul {f : Slice n r → ℝ} {F : (Fin n → ℝ) → ℝ}
    (hF : IsHarmonicExtension f F) (c : ℝ) :
    IsHarmonicExtension (c • f) (c • F) where
  agree_on_slice := fun S => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hF.agree_on_slice S]
  multilinear := fun i x t => by
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hF.multilinear i x t]
    ring
  harmonic := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]
    have hFh := hF.harmonic x
    calc ∑ i : Fin n, (c * F (Function.update x i 1) - c * F (Function.update x i 0))
        = c * ∑ i : Fin n, (F (Function.update x i 1) - F (Function.update x i 0)) := by
          rw [Finset.mul_sum]; congr 1; ext i; ring
      _ = c * 0 := by rw [hFh]
      _ = 0 := by ring
  degree_le := by
    obtain ⟨p, hp_deg, hp_eval⟩ := hF.degree_le
    refine ⟨c • p, ?_, ?_⟩
    · -- degree bound
      intro S hS
      simp only [coeff_smul]
      rw [hp_deg S hS]
      ring
    · -- evaluation
      intro x
      simp only [eval_smul, Pi.smul_apply, smul_eq_mul]
      rw [hp_eval x]

/-- For `r ≤ n`, harmonicExtension respects addition (by uniqueness of harmonic extensions). -/
lemma harmonicExtension_add (hrn : r ≤ n) (f g : Slice n r → ℝ) :
    harmonicExtension (f + g) = harmonicExtension f + harmonicExtension g := by
  -- Both sides are harmonic extensions of f + g
  have hFG : IsHarmonicExtension (f + g) (harmonicExtension f + harmonicExtension g) :=
    isHarmonicExtension_add (harmonicExtension_spec f) (harmonicExtension_spec g)
  have hsum : IsHarmonicExtension (f + g) (harmonicExtension (f + g)) :=
    harmonicExtension_spec (f + g)
  -- By uniqueness, they are equal
  exact harmonicExtension_unique (n := n) (r := r) hrn (f + g)
    (harmonicExtension (f + g)) (harmonicExtension f + harmonicExtension g) hsum hFG

/-- For `r ≤ n`, harmonicExtension respects scalar multiplication. -/
lemma harmonicExtension_smul (hrn : r ≤ n) (c : ℝ) (f : Slice n r → ℝ) :
    harmonicExtension (c • f) = c • harmonicExtension f := by
  have hcF : IsHarmonicExtension (c • f) (c • harmonicExtension f) :=
    isHarmonicExtension_smul (harmonicExtension_spec f) c
  have hsmul : IsHarmonicExtension (c • f) (harmonicExtension (c • f)) :=
    harmonicExtension_spec (c • f)
  exact harmonicExtension_unique (n := n) (r := r) hrn (c • f)
    (harmonicExtension (c • f)) (c • harmonicExtension f) hsmul hcF

/-- The zero function has zero as its harmonic extension. -/
lemma isHarmonicExtension_zero : IsHarmonicExtension (0 : Slice n r → ℝ) (0 : (Fin n → ℝ) → ℝ) where
  agree_on_slice := fun _ => by simp
  multilinear := fun _ _ _ => by simp
  harmonic := fun _ => by simp
  degree_le := by
    refine ⟨0, ?_, ?_⟩
    · intro S _; simp only [coeff_zero]
    · intro x
      simp [MultilinearPoly.eval]

/-- For `r ≤ n`, harmonicExtension of zero is zero. -/
lemma harmonicExtension_zero (hrn : r ≤ n) :
    harmonicExtension (0 : Slice n r → ℝ) = 0 := by
  have hext : IsHarmonicExtension (0 : Slice n r → ℝ) (harmonicExtension (0 : Slice n r → ℝ)) :=
    harmonicExtension_spec (0 : Slice n r → ℝ)
  have h0 : IsHarmonicExtension (0 : Slice n r → ℝ) (0 : (Fin n → ℝ) → ℝ) :=
    isHarmonicExtension_zero
  exact harmonicExtension_unique (n := n) (r := r) hrn
    (0 : Slice n r → ℝ) (harmonicExtension 0) 0 hext h0

/-- For `r ≤ n`, harmonicExtension respects finite sums. -/
lemma harmonicExtension_sum
    (hrn : r ≤ n) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Slice n r → ℝ) :
    harmonicExtension (∑ i ∈ s, f i) = ∑ i ∈ s, harmonicExtension (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact harmonicExtension_zero (n := n) (r := r) hrn
  | insert a s' ha' ih =>
    rw [Finset.sum_insert ha', Finset.sum_insert ha']
    rw [harmonicExtension_add (n := n) (r := r) hrn, ih]

/-! ### harmonicExtension as a LinearMap -/

/-- harmonicExtension as a linear map from slice functions to cube functions (for `r ≤ n`, where
the extension is unique and hence linear). -/
noncomputable def harmonicExtensionLinearMap (hrn : r ≤ n) :
    (Slice n r → ℝ) →ₗ[ℝ] ((Fin n → ℝ) → ℝ) where
  toFun := harmonicExtension
  map_add' := by
    intro f g
    simpa using harmonicExtension_add (n := n) (r := r) hrn f g
  map_smul' := by
    intro c f
    simpa using harmonicExtension_smul (n := n) (r := r) hrn c f

/-- harmonicExtension agrees with the slice function on slice points. -/
lemma harmonicExtension_agree_on_slice (f : Slice n r → ℝ) (S : Slice n r) :
    harmonicExtension f (fun i => if i ∈ S.1 then 1 else 0) = f S :=
  (harmonicExtension_spec f).agree_on_slice S

/-- For `r ≤ n`, `harmonicExtension f = 0` if and only if `f = 0`. The forward direction holds
because the extension agrees with `f` on the slice. -/
lemma harmonicExtension_eq_zero_iff (hrn : r ≤ n) (f : Slice n r → ℝ) :
    harmonicExtension f = 0 ↔ f = 0 := by
  constructor
  · -- (→): evaluate at the slice points
    intro h
    ext S
    have : harmonicExtension f (fun i => if i ∈ S.1 then 1 else 0) = 0 := by
      rw [h]; rfl
    rw [harmonicExtension_agree_on_slice] at this
    exact this
  · -- (←): `harmonicExtension_zero`
    intro h
    rw [h]
    exact harmonicExtension_zero (n := n) (r := r) hrn

/-- harmonicExtension is injective: if harmonicExtension f = harmonicExtension g, then f = g,
since both extensions agree with their functions on the slice. -/
lemma harmonicExtension_injective (_hr : 0 < r) (_hrn : r < n) :
    Function.Injective (harmonicExtension (n := n) (r := r)) := by
  intro f g h
  ext S
  have hf := harmonicExtension_agree_on_slice f S
  have hg := harmonicExtension_agree_on_slice g S
  have heq : harmonicExtension f (fun i => if i ∈ S.1 then 1 else 0) =
             harmonicExtension g (fun i => if i ∈ S.1 then 1 else 0) := by
    rw [h]
  rw [hf, hg] at heq
  exact heq

/-- The linear map harmonicExtensionLinearMap is injective. -/
lemma harmonicExtensionLinearMap_injective (hr : 0 < r) (hrn : r < n) :
    Function.Injective (harmonicExtensionLinearMap (n := n) (r := r) (Nat.le_of_lt hrn)) :=
  harmonicExtension_injective hr hrn

/-- The kernel of harmonicExtensionLinearMap is trivial. -/
lemma harmonicExtensionLinearMap_ker (hr : 0 < r) (hrn : r < n) :
    LinearMap.ker (harmonicExtensionLinearMap (n := n) (r := r) (Nat.le_of_lt hrn)) = ⊥ := by
  rw [LinearMap.ker_eq_bot]
  exact harmonicExtensionLinearMap_injective hr hrn

end
end Slice
