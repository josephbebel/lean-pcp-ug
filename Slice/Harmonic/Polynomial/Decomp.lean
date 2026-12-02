import Gaussian.Linear.MultilinearParseval
import Slice.Harmonic.Polynomial.Dimension
import Boolean.Polynomial.Permute
import Slice.Fourier.ParsevalVariance
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Fourier.BoundedContinuousFunctionChar
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasureExt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Finset


/-!
# Harmonic last-coordinate decomposition

The standard decomposition of a harmonic multilinear function along the last coordinate. The
file defines the function-level notions of multilinearity and harmonicity, and then decomposes
`F(x', t)` into base and slope terms in `t`.

This is the structural input for the Dunkl / Filmus uniqueness and existence
arguments for harmonic extensions.
-/

namespace Slice

open BigOperators Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-! ### General harmonic multilinear infrastructure

The uniqueness part of Dunkl's theorem is most naturally proved for *any*
harmonic multilinear function `F : ℝ^n → ℝ` (represented as `Fin n → ℝ → ℝ`),
not just for the specific choice `harmonicExtension f`.

We therefore isolate the two function-level predicates used in
`IsHarmonicExtension`:
- multilinearity in each coordinate (affine restriction to every line parallel to an axis),
- harmonicity (sum of discrete partial derivatives is 0).

The first step is a decomposition along the last coordinate `x_{n}`:
write `F(x',t)` as `B(x') + t * A(x')` where
`B(x') = F(x',0)` and `A(x') = F(x',1) - F(x',0)`.
Harmonicity then implies:
1) `A` is harmonic in `n-1` variables,
2) `A = - Δ B` where `Δ` is the harmonicity operator in `n-1` variables.

This decomposition drives the standard induction on `n` for the injectivity lemma
(`F|_{|x|=r} = 0` forces `F = 0` under a degree bound), and it is also how Filmus and
Filmus–Kindler–Mossel–Wimmer build the harmonic extension recursively. -/

/-- Multilinearity of a function `F : ℝ^n → ℝ`, expressed via `Function.update`. -/
def IsMultilinearFn {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ (i : Fin n) (x : Fin n → ℝ) (t : ℝ),
    F (Function.update x i t) =
      (1 - t) * F (Function.update x i 0) + t * F (Function.update x i 1)

/-- Harmonicity of a function `F : ℝ^n → ℝ`, expressed via discrete derivatives. -/
def IsHarmonicFn {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop :=
  ∀ x : Fin n → ℝ, ∑ i : Fin n, (F (Function.update x i 1) - F (Function.update x i 0)) = 0

namespace HarmonicDecomp
open Boolean

open scoped BigOperators

/-- Extend a point `x : ℝ^m` to `ℝ^(m+1)` by appending a last coordinate `t`. -/
def extendLast {m : ℕ} (x : Fin m → ℝ) (t : ℝ) : Fin (m + 1) → ℝ :=
  Fin.lastCases t (fun i => x i)

lemma extendLast_castSucc {m : ℕ} (x : Fin m → ℝ) (t : ℝ) (i : Fin m) :
    extendLast x t (Fin.castSucc i) = x i := by
  simp [extendLast]

lemma extendLast_last {m : ℕ} (x : Fin m → ℝ) (t : ℝ) :
    extendLast x t (Fin.last m) = t := by
  simp [extendLast]

lemma extendLast_update_castSucc {m : ℕ} (x : Fin m → ℝ) (t : ℝ) (i : Fin m) (s : ℝ) :
    extendLast (Function.update x i s) t =
      Function.update (extendLast x t) (Fin.castSucc i) s := by
  ext j
  -- Split `j : Fin (m+1)` into `castSucc` vs `last`.
  refine Fin.lastCases ?lastCase ?castCase j
  · -- case `j = last`
    have hne : (Fin.last m : Fin (m + 1)) ≠ Fin.castSucc i := by
      intro h
      have hval := congrArg Fin.val h
      have hm : m = (i : ℕ) := by simpa using hval
      have : (i : ℕ) < (i : ℕ) := by simpa [hm] using i.isLt
      exact (Nat.lt_irrefl _ this).elim
    simp [extendLast, Function.update, hne]
  · intro j'
    by_cases hji : j' = i
    · subst hji
      simp [extendLast, Function.update]
    · simp [extendLast, Function.update, hji]

lemma extendLast_update_last {m : ℕ} (x : Fin m → ℝ) (t s : ℝ) :
    Function.update (extendLast x t) (Fin.last m) s = extendLast x s := by
  ext j
  refine Fin.lastCases ?lastCase ?castCase j
  · simp [extendLast, Function.update]
  · intro j'
    simp [extendLast, Function.update]

/-- The base component `B(x) = F(x, 0)` of `F : ℝ^(m+1) → ℝ` in the decomposition
`F(x, t) = B(x) + t · A(x)` along the last coordinate. -/
def base {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) : (Fin m → ℝ) → ℝ :=
  fun x => F (extendLast x 0)

/-- The slope component `A(x) = F(x, 1) - F(x, 0)` of `F : ℝ^(m+1) → ℝ` in the decomposition
`F(x, t) = B(x) + t · A(x)` along the last coordinate. -/
def slope {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) : (Fin m → ℝ) → ℝ :=
  fun x => F (extendLast x 1) - F (extendLast x 0)

lemma slope_eq_update_last {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (x : Fin m → ℝ) :
    slope F x =
      F (Function.update (extendLast x 0) (Fin.last m) 1) -
      F (Function.update (extendLast x 0) (Fin.last m) 0) := by
  simp [slope, extendLast_update_last]

/-- If `F` is multilinear, then the decomposition `F(x,t) = base(x) + t * slope(x)` holds. -/
lemma extendLast_decomp {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (hF : IsMultilinearFn F)
    (x : Fin m → ℝ) (t : ℝ) :
    F (extendLast x t) = base F x + t * slope F x := by
  have h := hF (Fin.last m) (extendLast x 0) t
  have ht : Function.update (extendLast x 0) (Fin.last m) t = extendLast x t := by
    simpa using (extendLast_update_last (m := m) x 0 t)
  have h0 : Function.update (extendLast x 0) (Fin.last m) 0 = extendLast x 0 := by
    simpa using (extendLast_update_last (m := m) x 0 0)
  have h1 : Function.update (extendLast x 0) (Fin.last m) 1 = extendLast x 1 := by
    simpa using (extendLast_update_last (m := m) x 0 1)
  have h' :
      F (extendLast x t) = (1 - t) * F (extendLast x 0) + t * F (extendLast x 1) := by
    simpa [ht, h0, h1] using h
  -- `base F x = F(extendLast x 0)` and `slope F x = F(extendLast x 1) - F(extendLast x 0)`.
  simpa [base, slope] using (by
    calc
      F (extendLast x t)
          = (1 - t) * F (extendLast x 0) + t * F (extendLast x 1) := h'
      _ = F (extendLast x 0) + t * (F (extendLast x 1) - F (extendLast x 0)) := by ring)

lemma base_multilinear {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (hF : IsMultilinearFn F) :
    IsMultilinearFn (base F) := by
  intro i x t
  simp [base]
  -- Update in the first m coordinates is the same as updating after extension.
  have h_upd := extendLast_update_castSucc (m := m) x 0 i t
  have h_upd0 := extendLast_update_castSucc (m := m) x 0 i 0
  have h_upd1 := extendLast_update_castSucc (m := m) x 0 i 1
  simpa [h_upd, h_upd0, h_upd1] using (hF (Fin.castSucc i) (extendLast x 0) t)

lemma slope_multilinear {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (hF : IsMultilinearFn F) :
    IsMultilinearFn (slope F) := by
  intro i x t
  simp [slope]
  have h_upd1 := extendLast_update_castSucc (m := m) x 1 i t
  have h_upd10 := extendLast_update_castSucc (m := m) x 1 i 0
  have h_upd11 := extendLast_update_castSucc (m := m) x 1 i 1
  have h_upd0 := extendLast_update_castSucc (m := m) x 0 i t
  have h_upd00 := extendLast_update_castSucc (m := m) x 0 i 0
  have h_upd01 := extendLast_update_castSucc (m := m) x 0 i 1
  -- Apply multilinearity of F at coordinate castSucc i, once at last=t=1 and once at last=t=0,
  -- then subtract the two identities.
  have h1 := hF (Fin.castSucc i) (extendLast x 1) t
  have h0 := hF (Fin.castSucc i) (extendLast x 0) t
  have h1' : F (extendLast (Function.update x i t) 1) =
      (1 - t) * F (extendLast (Function.update x i 0) 1) + t * F (extendLast (Function.update x i 1) 1) := by
    simpa [h_upd1, h_upd10, h_upd11] using h1
  have h0' : F (extendLast (Function.update x i t) 0) =
      (1 - t) * F (extendLast (Function.update x i 0) 0) + t * F (extendLast (Function.update x i 1) 0) := by
    simpa [h_upd0, h_upd00, h_upd01] using h0
  calc
      F (extendLast (Function.update x i t) 1) - F (extendLast (Function.update x i t) 0)
          = ((1 - t) * F (extendLast (Function.update x i 0) 1) + t * F (extendLast (Function.update x i 1) 1)) -
              ((1 - t) * F (extendLast (Function.update x i 0) 0) + t * F (extendLast (Function.update x i 1) 0)) := by
              simp [h1', h0']
      _ = (1 - t) * (F (extendLast (Function.update x i 0) 1) - F (extendLast (Function.update x i 0) 0)) +
            t * (F (extendLast (Function.update x i 1) 1) - F (extendLast (Function.update x i 1) 0)) := by
              ring

/-- Harmonicity of the `slope` component in `m` variables. -/
lemma slope_harmonic {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (hF : IsHarmonicFn F) :
    IsHarmonicFn (slope F) := by
  intro x
  classical
  -- Apply harmonicity at (x,1) and (x,0) and split off the last-coordinate term.
  have h1 := hF (extendLast x 1)
  have h0 := hF (extendLast x 0)
  rw [Fin.sum_univ_castSucc] at h1 h0
  let A1 : ℝ :=
    ∑ i : Fin m,
      (F (Function.update (extendLast x 1) (Fin.castSucc i) 1) -
        F (Function.update (extendLast x 1) (Fin.castSucc i) 0))
  let A0 : ℝ :=
    ∑ i : Fin m,
      (F (Function.update (extendLast x 0) (Fin.castSucc i) 1) -
        F (Function.update (extendLast x 0) (Fin.castSucc i) 0))
  -- The last-coordinate contribution is the same in both equations, so the castSucc sums match.
  have hlast :
      (F (Function.update (extendLast x 1) (Fin.last m) 1) -
        F (Function.update (extendLast x 1) (Fin.last m) 0)) =
      (F (Function.update (extendLast x 0) (Fin.last m) 1) -
        F (Function.update (extendLast x 0) (Fin.last m) 0)) := by
    simp [extendLast_update_last]
  have hcast :
      A1 = A0 := by
    dsimp [A1, A0] at *
    linarith [h1, h0, hlast]
  -- Rewrite the target harmonicity sum for `slope F` into `A1 - A0`.
  have hsum :
      (∑ i : Fin m, (slope F (Function.update x i 1) - slope F (Function.update x i 0))) =
        A1 - A0 := by
    -- The summand becomes the difference of the castSucc discrete derivatives at last=1 and last=0.
    simp [A1, A0, slope, extendLast_update_castSucc, Finset.sum_sub_distrib]
    ring
  have : (∑ i : Fin m, (slope F (Function.update x i 1) - slope F (Function.update x i 0))) = 0 := by
    simp [hsum, hcast]
  simpa [IsHarmonicFn] using this

/-- Harmonicity equation relating `base` and `slope`:

For `y = extendLast x 0` the harmonicity sum over `Fin (m+1)` splits as:
`(Δ base)(x) + slope(x) = 0`. -/
lemma base_slope_harmonic_relation {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ) (hF : IsHarmonicFn F) (x : Fin m → ℝ) :
    (∑ i : Fin m,
        (base F (Function.update x i 1) - base F (Function.update x i 0))) +
      slope F x = 0 := by
  classical
  -- Apply harmonicity at y = (x,0) and split off the last-coordinate contribution.
  have h := hF (extendLast x 0)
  rw [Fin.sum_univ_castSucc] at h
  have hfirst :
      (∑ i : Fin m,
            (F (extendLast (Function.update x i 1) 0) -
             F (extendLast (Function.update x i 0) 0))) +
        (F (extendLast x 1) - F (extendLast x 0)) = 0 := by
    simpa [extendLast_update_castSucc, extendLast_update_last] using h
  simpa [base, slope] using hfirst

/-! ### Degree bounds for base and slope

When F has a polynomial representation with bounded degree, the decomposition
components `base F` and `slope F` also have bounded degree. Specifically:
- If F has degree ≤ d, then `base F` has degree ≤ d
- If F has degree ≤ d and d ≥ 1, then `slope F` has degree ≤ d - 1

The intuition: F(x', t) = ∑_{S ⊆ [n]} c_S · ∏_{i∈S} y_i where y = (x', t).
- `base F` = F(x', 0) involves only S with n ∉ S, preserving degree
- `slope F` = F(x', 1) - F(x', 0) involves S with n ∈ S, effectively removing
  one coordinate and reducing degree by 1.
-/

/-- Embed a subset of Fin m into Fin (m+1) via castSucc. -/
def embedSubset {m : ℕ} (S : Finset (Fin m)) : Finset (Fin (m + 1)) :=
  S.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩

lemma mem_embedSubset {m : ℕ} (S : Finset (Fin m)) (j : Fin (m + 1)) :
    j ∈ embedSubset S ↔ ∃ i ∈ S, Fin.castSucc i = j := by
  simp [embedSubset]

lemma embedSubset_card {m : ℕ} (S : Finset (Fin m)) :
    (embedSubset S).card = S.card := Finset.card_map _

lemma last_not_mem_embedSubset {m : ℕ} (S : Finset (Fin m)) :
    Fin.last m ∉ embedSubset S := by
  simp only [mem_embedSubset, not_exists, not_and]
  intro i _
  exact (Fin.castSucc_lt_last i).ne

/-- The polynomial for `base F` when F has a polynomial representation.

If F(y) = ∑_S c_S · ∏_{i∈S} y_i, then
base F (x) = F(x, 0) = ∑_{S : last ∉ S} c_S · ∏_{i∈S∩[m]} x_i -/
def polyBase {m : ℕ} (p : MultilinearPoly (m + 1)) : MultilinearPoly m :=
  ⟨fun S => p.coeff (embedSubset S)⟩

/-- The polynomial for `slope F` when F has a polynomial representation.

If F(y) = ∑_S c_S · ∏_{i∈S} y_i, then
slope F (x) = F(x, 1) - F(x, 0) = ∑_{S : last ∈ S} c_S · ∏_{i∈S∩[m]} x_i -/
def polySlope {m : ℕ} (p : MultilinearPoly (m + 1)) : MultilinearPoly m :=
  ⟨fun S => p.coeff (insert (Fin.last m) (embedSubset S))⟩

lemma polyBase_coeff {m : ℕ} (p : MultilinearPoly (m + 1)) (S : Finset (Fin m)) :
    (polyBase p).coeff S = p.coeff (embedSubset S) := rfl

lemma polySlope_coeff {m : ℕ} (p : MultilinearPoly (m + 1)) (S : Finset (Fin m)) :
    (polySlope p).coeff S = p.coeff (insert (Fin.last m) (embedSubset S)) := rfl

/-- Degree bound for polyBase: if p has degree ≤ d, so does polyBase p. -/
lemma polyBase_hasDegreeAtMost {m : ℕ} (p : MultilinearPoly (m + 1)) (d : ℕ)
    (hp : MultilinearPoly.hasDegreeAtMost p d) :
    MultilinearPoly.hasDegreeAtMost (polyBase p) d := by
  intro S hS
  simp only [polyBase_coeff]
  apply hp
  rw [embedSubset_card]
  exact hS

/-- Degree bound for `polySlope`: if `p` has degree `≤ d` with `d ≥ 1`, then `polySlope p` has
degree `≤ d - 1`. -/
lemma polySlope_hasDegreeAtMost {m : ℕ} (p : MultilinearPoly (m + 1)) (d : ℕ) (hd : 1 ≤ d)
    (hp : MultilinearPoly.hasDegreeAtMost p d) :
    MultilinearPoly.hasDegreeAtMost (polySlope p) (d - 1) := by
  intro S hS
  simp only [polySlope_coeff]
  apply hp
  rw [Finset.card_insert_of_notMem (last_not_mem_embedSubset S), embedSubset_card]
  omega

/-- Evaluating `polyBase p` gives `base` of the evaluation of `p`. -/
lemma polyBase_eval_eq_base {m : ℕ} (p : MultilinearPoly (m + 1)) (x : Fin m → ℝ) :
    (polyBase p).eval x = base (fun y => p.eval y) x := by
  simp only [base, MultilinearPoly.eval, polyBase]
  -- The last coordinate of `extendLast x 0` is `0`, so on the right only the terms with
  -- `last ∉ T` survive, and these biject with the subsets `S` via `embedSubset`.
  -- If last m ∈ T, the product is 0
  have h_zero : ∀ T : Finset (Fin (m + 1)), Fin.last m ∈ T →
      p.coeff T * ∏ j ∈ T, extendLast x 0 j = 0 := by
    intro T hT
    rw [Finset.prod_eq_zero hT, mul_zero]
    simp [extendLast_last]
  have h_rhs : (∑ T : Finset (Fin (m + 1)), p.coeff T * ∏ j ∈ T, extendLast x 0 j) =
      ∑ T ∈ Finset.univ.filter (Fin.last m ∉ ·), p.coeff T * ∏ j ∈ T, extendLast x 0 j := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro T _ hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hT
    exact h_zero T hT
  rw [h_rhs]
  have h_bij : ∀ S : Finset (Fin m), Fin.last m ∉ embedSubset S := last_not_mem_embedSubset
  apply Finset.sum_bij' (fun S _ => embedSubset S)
    (fun T _ => T.preimage Fin.castSucc (Fin.castSucc_injective m).injOn)
  · -- hi: forward maps S into filtered set
    intro S _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h_bij S⟩
  · -- hj: backward maps T into univ
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    exact Finset.mem_univ _
  · -- left_inv: preimage(embedSubset S) = S
    intro S _
    ext i
    simp only [Finset.mem_preimage, mem_embedSubset]
    exact ⟨fun ⟨_, hj, heq⟩ => (Fin.castSucc_injective m) heq ▸ hj,
      fun hi => ⟨i, hi, rfl⟩⟩
  · -- right_inv: embedSubset(preimage T) = T
    intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    ext j
    simp only [mem_embedSubset, Finset.mem_preimage]
    constructor
    · intro ⟨i, hi, hieq⟩
      rw [← hieq]; exact hi
    · intro hj
      have hj_ne : j ≠ Fin.last m := fun h => hT (h ▸ hj)
      have hj_lt : j < Fin.last m := Fin.lt_last_iff_ne_last.mpr hj_ne
      exact ⟨j.castPred hj_lt.ne, by simp [Fin.castSucc_castPred, hj], by simp [Fin.castSucc_castPred]⟩
  · -- h: values match (f S = g (embedSubset S))
    intro S _
    congr 1
    simp only [embedSubset, Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    simp only [Function.Embedding.coeFn_mk, extendLast_castSucc]

/-- Evaluating `polySlope p` gives `slope` of the evaluation of `p`. -/
lemma polySlope_eval_eq_slope {m : ℕ} (p : MultilinearPoly (m + 1)) (x : Fin m → ℝ) :
    (polySlope p).eval x = slope (fun y => p.eval y) x := by
  simp only [slope, MultilinearPoly.eval, polySlope]
  -- Terms with `last ∉ T` cancel in the difference. For `last ∈ T` the product at `0`
  -- vanishes and the product at `1` is the product over `T.erase last`.
  rw [← Finset.sum_sub_distrib]
  let prodErase (T : Finset (Fin (m + 1))) : ℝ :=
    ∏ j ∈ T.erase (Fin.last m), extendLast x 1 j
  have h_diff : ∀ T : Finset (Fin (m + 1)),
      p.coeff T * ∏ j ∈ T, extendLast x 1 j - p.coeff T * ∏ j ∈ T, extendLast x 0 j =
      if Fin.last m ∈ T then p.coeff T * prodErase T else 0 := by
    intro T
    split_ifs with h
    · -- last m ∈ T: product at 0 is 0, product at 1 survives
      have h0 : ∏ j ∈ T, extendLast x 0 j = 0 := by
        apply Finset.prod_eq_zero h
        simp [extendLast_last]
      have h1 : ∏ j ∈ T, extendLast x 1 j = prodErase T := by
        rw [← Finset.prod_erase_mul T _ h]
        simp [extendLast_last, prodErase]
      rw [h0, mul_zero, sub_zero, h1]
    · -- last m ∉ T: both products are equal
      have heq : ∀ j ∈ T, extendLast x 1 j = extendLast x 0 j := by
        intro j hj
        have hj_ne : j ≠ Fin.last m := fun heq => h (heq ▸ hj)
        -- j = castSucc (castPred j), so both sides equal x (castPred j)
        conv_lhs => rw [← @Fin.castSucc_castPred m j hj_ne]
        conv_rhs => rw [← @Fin.castSucc_castPred m j hj_ne]
        simp only [extendLast_castSucc]
      rw [Finset.prod_congr rfl heq, sub_self]
  simp_rw [h_diff]
  -- The remaining terms biject with the subsets `S` via `T ↔ insert last (embedSubset S)`.
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  -- prodErase T = ∏_{i∈S} x_i when T = insert last (embed S)
  have h_prodErase_eq : ∀ S : Finset (Fin m),
      prodErase (insert (Fin.last m) (embedSubset S)) = ∏ i ∈ S, x i := by
    intro S
    have h_erase : (insert (Fin.last m) (embedSubset S)).erase (Fin.last m) = embedSubset S := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_insert, mem_embedSubset]
      constructor
      · intro ⟨hne, h_or⟩
        rcases h_or with rfl | ⟨i, hi, heq⟩
        · exact (hne rfl).elim
        · exact ⟨i, hi, heq⟩
      · intro ⟨i, hi, heq⟩
        refine ⟨?_, Or.inr ⟨i, hi, heq⟩⟩
        rw [← heq]
        exact (Fin.castSucc_lt_last i).ne
    simp only [prodErase, h_erase]
    simp only [embedSubset, Finset.prod_map, Function.Embedding.coeFn_mk, extendLast_castSucc]
  refine Finset.sum_bij'
    (fun S _ => insert (Fin.last m) (embedSubset S))
    (fun T _ => T.erase (Fin.last m) |>.preimage Fin.castSucc
      (Fin.castSucc_injective m).injOn)
    ?_ ?_ ?_ ?_ ?_
  · -- hi: S maps to filter (last ∈ insert last ...)
    intro S _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.mem_insert_self _ _
  · -- hj: T maps to univ
    intro T _
    exact Finset.mem_univ _
  · -- left inverse: S = fromFilter (toFilter S)
    intro S _
    ext i
    constructor
    · -- Forward: i ∈ preimage(erase(insert ...)) → i ∈ S
      intro hi_pre
      rw [Finset.mem_preimage] at hi_pre
      rw [Finset.mem_erase] at hi_pre
      obtain ⟨hne, hi_ins⟩ := hi_pre
      rw [Finset.mem_insert] at hi_ins
      rcases hi_ins with heq | hi_emb
      · exact (hne heq).elim
      · rw [mem_embedSubset] at hi_emb
        obtain ⟨i', hi', heq⟩ := hi_emb
        exact (Fin.castSucc_injective m) heq ▸ hi'
    · -- Backward: i ∈ S → i ∈ preimage(erase(insert ...))
      intro hi
      rw [Finset.mem_preimage, Finset.mem_erase, Finset.mem_insert]
      refine ⟨(Fin.castSucc_lt_last i).ne, Or.inr ?_⟩
      rw [mem_embedSubset]
      exact ⟨i, hi, rfl⟩
  · -- right inverse: T = toFilter (fromFilter T)
    intro T hT
    have hT_mem : Fin.last m ∈ T := by
      simp only [Finset.mem_filter] at hT
      exact hT.2
    ext j
    constructor
    · -- Forward: j ∈ insert(last, embed(preimage(...))) → j ∈ T
      intro hj_ins
      rw [Finset.mem_insert] at hj_ins
      rcases hj_ins with rfl | hj_emb
      · exact hT_mem
      · rw [mem_embedSubset] at hj_emb
        obtain ⟨i, hi_pre, heq⟩ := hj_emb
        rw [Finset.mem_preimage, Finset.mem_erase] at hi_pre
        rw [← heq]
        exact hi_pre.2
    · -- Backward: j ∈ T → j ∈ insert(last, embed(preimage(...)))
      intro hj
      rw [Finset.mem_insert]
      by_cases hjlast : j = Fin.last m
      · left; exact hjlast
      · right
        rw [mem_embedSubset]
        have hj_lt : j < Fin.last m := Fin.lt_last_iff_ne_last.mpr hjlast
        use j.castPred hj_lt.ne
        constructor
        · rw [Finset.mem_preimage, Finset.mem_erase]
          simp only [Fin.castSucc_castPred]
          exact ⟨hjlast, hj⟩
        · simp only [Fin.castSucc_castPred]
  · -- h: terms match (g(S) = f(toFilter(S)))
    intro S _
    rw [h_prodErase_eq]

end HarmonicDecomp

end Slice
