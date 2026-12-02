import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.Polynomial.Decomp
import Slice.Harmonic.Extension.Basic
import Slice.Harmonic.JohnsonEigenvalue
import Slice.Harmonic.FallingFactorialApprox
import Boolean.Cube.L2
import Boolean.Polynomial.Eval
open Finset

open Function
/-!
# Discrete derivatives of harmonic extensions

The discrete derivative `D_i F(x) = F(x|_{x_i=1}) - F(x|_{x_i=0})` of the harmonic extension of a
slice function `f` is again a harmonic extension, namely that of the restriction of `D_i F` to the
slice. This is used in Filmus, Kindler, Mossel and Wimmer (FKMW), *Invariance principle on the
slice* (CCC 2016), Section 5, to apply `L²` invariance (`Invariance.FKMW.l2_invariance_plike`) to
derivatives.

## Main results

* `discreteDerivative_multilinear`: `D_i` preserves multilinearity.
* `discreteDerivative_harmonic`: `D_i` preserves harmonicity (`∑_j D_j F = 0`).
* `discreteDerivative_degree_le`: if `F` is represented by a multilinear polynomial of degree at
  most `d`, so is `D_i F`. (The sharper bound `d - 1` is not proved here.)
* `discreteDerivative_isHarmonicExtension`, `harmonicExtension_derivativeSliceRestriction`:
  `D_i (harmonicExtension f)` is the harmonic extension of `derivativeSliceRestriction f i`.

Multilinearity holds because updates in different coordinates commute; harmonicity because
`D_i` commutes with the operator `∑_j D_j`.
-/

namespace Slice
open Boolean

open scoped BigOperators

variable {n : ℕ}

/-! ### The discrete derivative -/

/-- The discrete derivative of `F` in direction `i`:
`D_i F(x) = F(x|_{x_i=1}) - F(x|_{x_i=0})`. -/
noncomputable def discreteDerivativeFn (F : (Fin n → ℝ) → ℝ) (i : Fin n) : (Fin n → ℝ) → ℝ :=
  fun x => F (Function.update x i 1) - F (Function.update x i 0)

/-! ### Multilinearity is preserved -/

/-- Updates of a function `Fin n → α` in two different coordinates commute. -/
lemma update_comm {α : Type*} [DecidableEq (Fin n)] (x : Fin n → α) (i j : Fin n) (a b : α)
    (hij : i ≠ j) :
    Function.update (Function.update x i a) j b = update (update x j b) i a := by
  ext k
  simp only [update]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, hij, hij.symm]

/-- If `F` is multilinear (affine in each coordinate), then so is `D_i F`.

For `j ≠ i` the updates in directions `i` and `j` commute, so affinity of `F` in `x_j` passes to
`D_i F`; for `j = i`, `D_i F` does not depend on `x_i`. -/
lemma discreteDerivative_multilinear (F : (Fin n → ℝ) → ℝ) (hF : IsMultilinearFn F) (i : Fin n) :
    IsMultilinearFn (discreteDerivativeFn F i) := by
  intro j x t
  simp only [discreteDerivativeFn]
  by_cases hij : i = j
  · -- Case i = j: D_i F doesn't depend on x_i
    subst hij
    simp only [update_idem]
    ring
  · -- Case i ≠ j: use commutation of updates
    have h1 : update (update x j t) i 1 = update (update x i 1) j t := update_comm x j i t 1 (Ne.symm hij)
    have h0 : update (update x j t) i 0 = update (update x i 0) j t := update_comm x j i t 0 (Ne.symm hij)
    have h1' : update (update x j 0) i 1 = update (update x i 1) j 0 := update_comm x j i 0 1 (Ne.symm hij)
    have h0' : update (update x j 0) i 0 = update (update x i 0) j 0 := update_comm x j i 0 0 (Ne.symm hij)
    have h1'' : update (update x j 1) i 1 = update (update x i 1) j 1 := update_comm x j i 1 1 (Ne.symm hij)
    have h0'' : update (update x j 1) i 0 = update (update x i 0) j 1 := update_comm x j i 1 0 (Ne.symm hij)
    rw [h1, h0]
    -- Multilinearity of `F` in direction `j`.
    have hF1 := hF j (update x i 1) t
    have hF0 := hF j (update x i 0) t
    rw [hF1, hF0]
    rw [h1', h0', h1'', h0'']
    ring

/-! ### Harmonicity is preserved -/

/-- If `F` is harmonic, i.e. `∑_j D_j F(x) = 0` for all `x`, then so is `D_i F`, since
`∑_j D_j (D_i F) = D_i (∑_j D_j F) = 0`. -/
lemma discreteDerivative_harmonic (F : (Fin n → ℝ) → ℝ)
    (hF_harm : IsHarmonicFn F) (i : Fin n) :
    IsHarmonicFn (discreteDerivativeFn F i) := by
  intro x
  simp only [discreteDerivativeFn, IsHarmonicFn] at *
  -- The `j = i` term is `0`. With `y1 = update x i 1` and `y0 = update x i 0`, harmonicity at
  -- `y1` and `y0` gives `∑_{j≠i} D_j F(y1) = -(F y1 - F y0) = ∑_{j≠i} D_j F(y0)`, so the
  -- `j ≠ i` terms cancel.
  have h_i_term : F (update (update x i 1) i 1) - F (update (update x i 1) i 0) -
      (F (update (update x i 0) i 1) - F (update (update x i 0) i 0)) = 0 := by
    simp only [update_idem]; ring
  -- Split the sum at j = i
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.sum_insert (Finset.notMem_erase i _)]
  simp only [h_i_term, zero_add]
  -- For `j ≠ i`, swap the updates in coordinates `i` and `j`.
  have h_swap : ∀ j ∈ Finset.univ.erase i,
      F (update (update x j 1) i 1) - F (update (update x j 1) i 0) -
      (F (update (update x j 0) i 1) - F (update (update x j 0) i 0)) =
      (F (update (update x i 1) j 1) - F (update (update x i 1) j 0)) -
      (F (update (update x i 0) j 1) - F (update (update x i 0) j 0)) := by
    intro j hj
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    rw [update_comm x j i 1 1 hij, update_comm x j i 1 0 hij,
        update_comm x j i 0 1 hij, update_comm x j i 0 0 hij]
    ring
  rw [Finset.sum_congr rfl h_swap]
  rw [Finset.sum_sub_distrib]
  have h1 := hF_harm (update x i 1)
  have h0 := hF_harm (update x i 0)
  rw [← Finset.insert_erase (Finset.mem_univ i), Finset.sum_insert (Finset.notMem_erase i _)] at h1 h0
  simp only [update_idem] at h1 h0
  linarith

/-! ### Degree bound -/

/-- The multilinear polynomial representing the discrete derivative in direction `i`: for
`p(x) = ∑_S c_S ∏_{j∈S} x_j` it is `q(x) = ∑_{T : i∉T} c_{T ∪ {i}} ∏_{j∈T} x_j`, so that
`q.eval x = p.eval (update x i 1) - p.eval (update x i 0)` (`discreteDerivativePoly_eval`). -/
noncomputable def discreteDerivativePoly {n : ℕ} (p : MultilinearPoly n) (i : Fin n) :
    MultilinearPoly n :=
  ⟨fun T => if i ∈ T then 0 else p.coeff (insert i T)⟩

/-- If `p` has degree at most `d`, so does `discreteDerivativePoly p i`. -/
lemma discreteDerivativePoly_hasDegreeAtMost {n : ℕ} (p : MultilinearPoly n) (d : ℕ)
    (hp : MultilinearPoly.hasDegreeAtMost p d) (i : Fin n) :
    MultilinearPoly.hasDegreeAtMost (discreteDerivativePoly p i) d := by
  intro T hT
  simp only [discreteDerivativePoly]
  by_cases hi : i ∈ T
  · simp [hi]
  · simp only [hi, ↓reduceIte]
    apply hp
    -- `|T ∪ {i}| = |T| + 1` since `i ∉ T`.
    rw [Finset.card_insert_of_notMem hi]
    omega

/-- `discreteDerivativePoly p i` evaluates to the discrete derivative of `p` in direction `i`. -/
lemma discreteDerivativePoly_eval {n : ℕ} (p : MultilinearPoly n) (i : Fin n) (x : Fin n → ℝ) :
    (discreteDerivativePoly p i).eval x =
    p.eval (Function.update x i 1) - p.eval (Function.update x i 0) := by
  -- `MultilinearPoly.discrete_deriv`: the right side is `∑_{S ∋ i} c_S ∏_{j ∈ S \ {i}} x_j`.
  rw [MultilinearPoly.discrete_deriv]
  unfold discreteDerivativePoly MultilinearPoly.eval
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
  -- Reindex by the bijection `T ↦ T ∪ {i}` between `{T : i ∉ T}` and `{S : i ∈ S}`.
  refine Finset.sum_bij' (fun T _ => insert i T) (fun S _ => S.erase i) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
    exact Finset.mem_insert_self i T
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
    exact Finset.notMem_erase i S
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.erase_insert hT
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.insert_erase hS
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    simp only [Finset.erase_insert hT]

/-- If `F` is represented by a multilinear polynomial of degree at most `d`, then so is its discrete
derivative `D_i F`. -/
lemma discreteDerivative_degree_le (F : (Fin n → ℝ) → ℝ)
    (d : ℕ) (hd : ∃ p : MultilinearPoly n, MultilinearPoly.hasDegreeAtMost p d ∧ ∀ x, p.eval x = F x)
    (i : Fin n) :
    ∃ q : MultilinearPoly n, MultilinearPoly.hasDegreeAtMost q d ∧
      ∀ x, q.eval x = discreteDerivativeFn F i x := by
  obtain ⟨p, hp_deg, hp_eval⟩ := hd
  refine ⟨discreteDerivativePoly p i, ?_, ?_⟩
  · exact discreteDerivativePoly_hasDegreeAtMost p d hp_deg i
  · intro x
    rw [discreteDerivativePoly_eval, hp_eval, hp_eval]
    simp only [discreteDerivativeFn]

/-! ### `D_i F` is a harmonic extension -/

/-- The slice function `S ↦ D_i (harmonicExtension f)(1_S)`, the restriction of the discrete
derivative of the harmonic extension of `f` to the slice. -/
noncomputable def derivativeSliceRestriction {r : ℕ} (f : Slice n r → ℝ) (i : Fin n) :
    Slice n r → ℝ :=
  fun S => discreteDerivativeFn (harmonicExtension f) i (fun j => if j ∈ S.1 then 1 else 0)

/-- `D_i (harmonicExtension f)` is a harmonic extension of `derivativeSliceRestriction f i`: it
agrees with it on the slice, is multilinear and harmonic, and has degree at most
`min(r, n-r)`. -/
theorem discreteDerivative_isHarmonicExtension {r : ℕ} (f : Slice n r → ℝ)
    (i : Fin n) :
    IsHarmonicExtension (derivativeSliceRestriction f i) (discreteDerivativeFn (harmonicExtension f) i) := by
  have hF := harmonicExtension_spec f
  constructor
  · -- agree_on_slice
    intro S
    rfl
  · -- multilinear
    exact discreteDerivative_multilinear (harmonicExtension f) hF.multilinear i
  · -- harmonic
    exact discreteDerivative_harmonic (harmonicExtension f) hF.harmonic i
  · -- degree_le
    obtain ⟨p, hp_deg, hp_eval⟩ := hF.degree_le
    exact discreteDerivative_degree_le (harmonicExtension f) (min r (n - r)) ⟨p, hp_deg, hp_eval⟩ i

/-! ### Uniqueness -/

/-- For `r ≤ n`, the harmonic extension of `derivativeSliceRestriction f i` equals the discrete
derivative `D_i (harmonicExtension f)`, by uniqueness of harmonic extensions. -/
lemma harmonicExtension_derivativeSliceRestriction {r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ)
    (i : Fin n) :
    harmonicExtension (derivativeSliceRestriction f i) =
      discreteDerivativeFn (harmonicExtension f) i := by
  have hLHS := harmonicExtension_spec (derivativeSliceRestriction f i)
  have hRHS := discreteDerivative_isHarmonicExtension f i
  exact harmonicExtension_unique (n := n) (r := r) hrn (derivativeSliceRestriction f i)
    (harmonicExtension (derivativeSliceRestriction f i))
    (discreteDerivativeFn (harmonicExtension f) i)
    hLHS hRHS
