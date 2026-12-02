import Slice.FKN.DegreeOne
import Slice.FKN.LargeErrorRounding
import Slice.FKN.RandomSubcube
import Slice.FKN.FOW18
import Slice.FKN.Peeling.Core
import Slice.FKN.SmallError
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Real.Sqrt
import PCP.Dinur.LongCode.FKN
import Probability.Average.Lemmas
import Probability.Average.L2
import Boolean.Fourier.Walsh
import Slice.Profile.VarianceFormula
import Slice.Basic
import Slice.Lp.L2InnerCentered

/-!
# The FKN theorem for the multislice

Reference: Yuval Filmus, *FKN theorem for the multislice, with applications*, Section 3
(Theorem 1.1 and its inductive form Theorem 3.1), together with the base case from Filmus,
*Friedgut–Kalai–Naor theorem for slices of the Boolean cube* (cited there as [Fil16b], and
restated as Theorem 3.2).

The slice theorem is derived from an explicit affine approximant through Filmus's coefficient
clustering, random-subcube, slice-variance, and hypergeometric-rounding argument. The induction
on the number of colours is formalized here.

## Main definitions

* `degreeOneSubspace` and `degreeOneProjection` — the degree-≤1 subspace and its orthogonal
  projection in the finite-dimensional function space.
* `degreeOneResidualSq` — `‖f^{>1}‖²`, the squared L2 distance from `f` to that projection.
* `orIndicator` — the `c = 2` "OR of a coordinate set" function `max_{i ∈ S} x_{i1}` appearing in
  Filmus's slice theorem.

## Main results

* `fkn_multislice_induction` — Theorem 3.1, the statement proved by induction on the number of
  colours.
* `fkn_slice_filmus_coefficients` — Filmus's slice theorem (Theorem 3.2) in its explicit
  coefficient form.
* `fkn_slice_filmus_of_approximation` and `fkn_slice_filmus` — invariant and projection forms,
  both derived from the coefficient form.
* `fow18_degreeOne_fourth_moment` — the fourth-moment estimate for degree-one functions on
  balanced multislices (the hypercontractivity input the paper cites from Filmus, O'Donnell and
  Wu, [FOW18a]), proved in `Slice.FKN.FOW18`.
* `fkn_multislice` — Theorem 1.1, assembled from the induction and that estimate.
-/

noncomputable section

open scoped BigOperators InnerProductSpace
open Finset

namespace Slice.FKN

/-! ## Squared distance to the degree-≤1 subspace -/

/-- The affine degree-≤1 functions form a real linear subspace of the finite-dimensional function
space on the multislice. -/
def degreeOneSubspace (n c : ℕ) (κ : Fin c → ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Multislice n c κ)) where
  carrier := {f | IsDegreeOne (WithLp.ofLp f)}
  zero_mem' := by
    change IsDegreeOne (fun _ : Multislice n c κ => 0)
    exact isPolyDegreeOne_const 0
  add_mem' := by
    intro f g hf hg
    change IsDegreeOne (fun u => WithLp.ofLp f u + WithLp.ofLp g u)
    exact IsPolyDegreeOne.add hf hg
  smul_mem' := by
    intro r f hf
    change IsDegreeOne (fun u => r * WithLp.ofLp f u)
    exact IsPolyDegreeOne.smul r hf

/-- Orthogonal projection of a function onto the affine degree-≤1 subspace. -/
def degreeOneProjection (n c : ℕ) (κ : Fin c → ℕ) (F : Multislice n c κ → ℝ) :
    Multislice n c κ → ℝ :=
  WithLp.ofLp ((degreeOneSubspace n c κ).starProjection (WithLp.toLp 2 F))

/-- The degree-one projection is itself degree one. -/
theorem isDegreeOne_degreeOneProjection (n c : ℕ) (κ : Fin c → ℕ)
    (F : Multislice n c κ → ℝ) : IsDegreeOne (degreeOneProjection n c κ F) := by
  exact (degreeOneSubspace n c κ).starProjection_apply_mem (WithLp.toLp 2 F)

/-- A uniform mean of real squares is the squared Euclidean norm divided by the cardinality of the
domain. -/
theorem avg_sq_eq_euclidean_norm_sq_div {α : Type*} [Fintype α] (h : α → ℝ) :
    Probability.avg (fun x => (h x) ^ 2) = ‖WithLp.toLp 2 h‖ ^ 2 / (Fintype.card α : ℝ) := by
  unfold Probability.avg
  rw [EuclideanSpace.real_norm_sq_eq]

/-- **`‖f^{>1}‖²`**, the squared L2-distance from `f` to the degree-≤1 subspace, evaluated at
the orthogonal projection. -/
def degreeOneResidualSq (n c : ℕ) (κ : Fin c → ℕ) (F : Multislice n c κ → ℝ) : ℝ :=
  Probability.avg (fun u => (F u - degreeOneProjection n c κ F u) ^ 2)

/-- The orthogonal degree-one projection minimizes mean squared error among all degree-one
functions. The slice FKN theorem uses this to pass from an approximating degree-one function to
the projection. -/
theorem degreeOneResidualSq_le (n c : ℕ) (κ : Fin c → ℕ)
    (F ell : Multislice n c κ → ℝ) (hell : IsDegreeOne ell) :
    degreeOneResidualSq n c κ F ≤ Probability.avg (fun u => (F u - ell u) ^ 2) := by
  let S := degreeOneSubspace n c κ
  let x : EuclideanSpace ℝ (Multislice n c κ) := WithLp.toLp 2 F
  let y : EuclideanSpace ℝ (Multislice n c κ) := WithLp.toLp 2 ell
  have hy : y ∈ S := by
    change IsDegreeOne ell
    exact hell
  have hprojSub : S.starProjection x - y ∈ S :=
    S.sub_mem (S.starProjection_apply_mem x) hy
  have hortho : ⟪(x - S.starProjection x), (S.starProjection x - y)⟫_ℝ = 0 :=
    S.starProjection_inner_eq_zero x _ hprojSub
  have hdecomp :
      ‖x - y‖ ^ 2 = ‖x - S.starProjection x‖ ^ 2 + ‖S.starProjection x - y‖ ^ 2 := by
    calc
      ‖x - y‖ ^ 2 = ‖(x - S.starProjection x) + (S.starProjection x - y)‖ ^ 2 := by
        congr 2
        abel
      _ = _ := by
        simpa only [pow_two] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
  have hsq : ‖x - S.starProjection x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    nlinarith [sq_nonneg ‖S.starProjection x - y‖]
  have hleft :
      WithLp.toLp 2 (fun u => F u - degreeOneProjection n c κ F u) =
        x - S.starProjection x := by
    ext u
    rfl
  have hright : WithLp.toLp 2 (fun u => F u - ell u) = x - y := by
    ext u
    rfl
  rw [degreeOneResidualSq, avg_sq_eq_euclidean_norm_sq_div,
    avg_sq_eq_euclidean_norm_sq_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [hleft, hright]
  exact hsq

/-- The `c = 2` "OR of a coordinate set" function `max_{i ∈ S} x_{i1}` from Filmus's theorem:
`1` if some coordinate in `S` has colour `1`, else `0`. -/
def orIndicator {n : ℕ} {κ : Fin 2 → ℕ} (S : Finset (Fin n)) : Multislice n 2 κ → ℝ := by
  classical
  exact fun u => if ∃ i ∈ S, u.val i = 1 then 1 else 0

/-- The binary multislice with colour-`1` weight `k` is exactly the Johnson slice of `k`-subsets.
This is Filmus's identification used by every counting and random-subcube step. -/
def binaryMultisliceEquivSlice {n k : ℕ} {κ : Fin 2 → ℕ}
    (hκ0 : κ 0 = n - k) (hκ1 : κ 1 = k) : Multislice n 2 κ ≃ Slice n k where
  toFun u := ⟨Finset.univ.filter (fun j => u.val j = 1), by rw [u.property 1, hκ1]⟩
  invFun S := ⟨fun j => if j ∈ S.val then 1 else 0, by
    intro i
    fin_cases i
    · change (Finset.univ.filter (fun j : Fin n =>
          (if j ∈ S.val then (1 : Fin 2) else 0) = 0)).card = κ 0
      have hfilter :
          Finset.univ.filter (fun j : Fin n => (if j ∈ S.val then (1 : Fin 2) else 0) = 0) =
            Finset.univ \ S.val := by
          ext j
          by_cases hj : j ∈ S.val <;> simp [hj]
      rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ S.val),
        Finset.card_univ, Fintype.card_fin, S.property, hκ0]
    · change (Finset.univ.filter (fun j : Fin n =>
          (if j ∈ S.val then (1 : Fin 2) else 0) = 1)).card = κ 1
      have hfilter :
          Finset.univ.filter (fun j : Fin n => (if j ∈ S.val then (1 : Fin 2) else 0) = 1) =
            S.val := by
          ext j
          by_cases hj : j ∈ S.val <;> simp [hj]
      rw [hfilter, S.property, hκ1]⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    by_cases hj : u.val j = 1
    · simp [hj]
    · have hj0 : u.val j = 0 := by
        apply Fin.ext
        omega
      simp [hj0]
  right_inv S := by
    apply Subtype.ext
    ext j
    simp

/-- A binary coordinate sum transported through `binaryMultisliceEquivSlice` is the ordinary sum
over the corresponding `k`-subset. -/
theorem sum_coordIndicator_binaryEquiv {n k : ℕ} {κ : Fin 2 → ℕ}
    (hκ0 : κ 0 = n - k) (hκ1 : κ 1 = k) (d : Fin n → ℝ) (S : Slice n k) :
    (∑ j : Fin n, d j * coordIndicator j 1 ((binaryMultisliceEquivSlice hκ0 hκ1).symm S)) =
      ∑ j ∈ S.val, d j := by
  classical
  rw [show S.val = Finset.univ.filter (fun j => j ∈ S.val) by
    ext j
    simp]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ S.val <;>
    simp [binaryMultisliceEquivSlice, coordIndicator, hj]

/-- The multislice OR is exactly the slice OR under `binaryMultisliceEquivSlice`. -/
theorem orIndicator_binaryEquiv {n k : ℕ} {κ : Fin 2 → ℕ}
    (hκ0 : κ 0 = n - k) (hκ1 : κ 1 = k) (S : Finset (Fin n)) (T : Slice n k) :
    orIndicator S ((binaryMultisliceEquivSlice hκ0 hκ1).symm T) = sliceOrIndicator S T := by
  classical
  have hexists :
      (∃ i ∈ S, ((binaryMultisliceEquivSlice hκ0 hκ1).symm T).val i = 1) ↔
        (T.val ∩ S).Nonempty := by
    constructor
    · rintro ⟨i, hiS, hiOne⟩
      have hiT : i ∈ T.val := by
        simpa [binaryMultisliceEquivSlice] using hiOne
      exact ⟨i, Finset.mem_inter.mpr ⟨hiT, hiS⟩⟩
    · rintro ⟨i, hi⟩
      obtain ⟨hiT, hiS⟩ := Finset.mem_inter.mp hi
      refine ⟨i, hiS, ?_⟩
      simp [binaryMultisliceEquivSlice, hiT]
  unfold orIndicator sliceOrIndicator
  rw [if_congr hexists rfl rfl]
  simp

/-- Squared distance to `{0,1}` is the nearer of the two squared distances, split at `1/2`. -/
theorem distToSet_zero_one_sq (x : ℝ) :
    distToSet x ({0, 1} : Finset ℝ) ^ 2 =
      if x ≤ 1 / 2 then x ^ 2 else (x - 1) ^ 2 := by
  have hdist : distToSet x ({0, 1} : Finset ℝ) = min |x| |x - 1| := by
    simp [distToSet]
  rw [hdist]
  by_cases hx : x ≤ 1 / 2
  · rw [ite_eq_left hx, min_eq_left]
    · exact sq_abs x
    · exact (sq_le_sq).mp (by nlinarith)
  · rw [ite_eq_right hx, min_eq_right]
    · exact sq_abs (x - 1)
    · exact (sq_le_sq).mp (by nlinarith)

/-- Filmus Lemma 4.1's pointwise two-point estimate. If a coefficient increment is nonnegative,
the Boolean-distance errors before and after that increment control its distance to `{0,1}`. -/
theorem distToSet_add_sq_lower_bound (r δ : ℝ) (hδ : 0 ≤ δ) :
    (1 / 2 : ℝ) * distToSet δ ({0, 1} : Finset ℝ) ^ 2 ≤
      distToSet r ({0, 1} : Finset ℝ) ^ 2 +
        distToSet (r + δ) ({0, 1} : Finset ℝ) ^ 2 := by
  rw [distToSet_zero_one_sq, distToSet_zero_one_sq, distToSet_zero_one_sq]
  split_ifs with hδhalf hrhalf hrδhalf <;>
    nlinarith [sq_nonneg (2 * r + δ), sq_nonneg (2 * r + δ - 1),
      sq_nonneg (2 * r + δ - 2), sq_nonneg δ, sq_nonneg (δ - 1)]

/-- The exact one-in/one-out fibre probability used in Filmus Lemma 4.1. -/
theorem slice_one_zero_probability {n k : ℕ} (hk : 1 < k) (hkn : k < n)
    (i j : Fin n) (hij : i ≠ j) :
    Probability.avg (fun S : Slice n k => if j ∈ S.val ∧ i ∉ S.val then (1 : ℝ) else 0) =
      (k : ℝ) * (n - k : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) := by
  let xj := Slice.coordIndicator (n := n) (m := k) j
  let xi := Slice.coordIndicator (n := n) (m := k) i
  let p : ℝ := (k : ℝ) / (n : ℝ)
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn.le)
  have hmeanj : Probability.avg xj = p := by
    exact mean_coordIndicator (n := n) (m := k) (by omega) hkn.le j
  have hmeani : Probability.avg xi = p := by
    exact mean_coordIndicator (n := n) (m := k) (by omega) hkn.le i
  have hcov := l2Inner_centeredCoordIndicator_ne
    (n := n) (m := k) hk hkn j i (Ne.symm hij)
  have hcovExpand :
      Probability.avg (fun S : Slice n k => (xj S - p) * (xi S - p)) =
        Probability.avg (fun S => xj S * xi S) - p ^ 2 := by
    rw [show (fun S : Slice n k => (xj S - p) * (xi S - p)) =
        (fun S => xj S * xi S +
          ((-p) * xj S + ((-p) * xi S + p ^ 2))) by
      funext S
      ring]
    rw [Probability.avg_add, Probability.avg_add, Probability.avg_add, Probability.avg_mul_left,
      Probability.avg_mul_left, Probability.avg_const, hmeanj, hmeani]
    ring
  change Probability.avg (fun S : Slice n k =>
    (xj S - p) * (xi S - p)) = _ at hcov
  rw [hcovExpand] at hcov
  have hevent :
      (fun S : Slice n k => if j ∈ S.val ∧ i ∉ S.val then (1 : ℝ) else 0) =
        (fun S => xj S - xj S * xi S) := by
    funext S
    by_cases hj : j ∈ S.val <;> by_cases hi : i ∈ S.val <;>
      simp [xj, xi, Slice.coordIndicator, hj, hi]
  rw [hevent, Probability.avg_sub, hmeanj]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  dsimp [p] at hcov ⊢
  field_simp [hnR, hn1R] at hcov ⊢
  apply (mul_left_cancel₀ hnR)
  ring_nf at hcov ⊢
  linarith

/-- The one-in/one-out probability transported back to the binary multislice coordinates. -/
theorem binary_one_zero_probability {n k : ℕ} {κ : Fin 2 → ℕ}
    (hκ0 : κ 0 = n - k) (hκ1 : κ 1 = k) (hk : 1 < k) (hkn : k < n)
    (i j : Fin n) (hij : i ≠ j) :
    Probability.avg (fun u : Multislice n 2 κ =>
      if u.val j = 1 ∧ u.val i = 0 then (1 : ℝ) else 0) =
      (k : ℝ) * (n - k : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) := by
  let e := binaryMultisliceEquivSlice hκ0 hκ1
  let eventSlice : Slice n k → ℝ := fun S =>
    if j ∈ S.val ∧ i ∉ S.val then 1 else 0
  have htransport :
      Probability.avg (fun u : Multislice n 2 κ =>
        if u.val j = 1 ∧ u.val i = 0 then (1 : ℝ) else 0) = Probability.avg eventSlice := by
    unfold Probability.avg
    have hsum : (∑ u : Multislice n 2 κ,
        if u.val j = 1 ∧ u.val i = 0 then (1 : ℝ) else 0) =
        ∑ u : Multislice n 2 κ, eventSlice (e u) := by
      apply Finset.sum_congr rfl
      intro u _
      have finTwoCases (z : Fin 2) : z = 0 ∨ z = 1 := by
        have hz : z.val = 0 ∨ z.val = 1 := by omega
        rcases hz with hz | hz
        · exact Or.inl (Fin.ext hz)
        · exact Or.inr (Fin.ext hz)
      have hiCases := finTwoCases (u.val i)
      have hjCases := finTwoCases (u.val j)
      rcases hiCases with hi | hi <;> rcases hjCases with hj | hj <;>
        simp [eventSlice, e, binaryMultisliceEquivSlice, hi, hj]
    calc
      _ = (∑ u : Multislice n 2 κ, eventSlice (e u)) /
          (Fintype.card (Multislice n 2 κ) : ℝ) := by rw [hsum]
      _ = _ := by rw [e.sum_comp eventSlice, Fintype.card_congr e]
  rw [htransport]
  exact slice_one_zero_probability hk hkn i j hij

/-- In the range `2 ≤ k ≤ n/2`, Filmus's one-in/one-out fibre has probability at least
`(k/n)/2`. This is the numerical estimate used in Lemma 4.1. -/
theorem one_zero_probability_lower {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    (k : ℝ) / (n : ℝ) / 2 ≤
      (k : ℝ) * (n - k : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) := by
  have hn : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnRgt : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hn1pos : 0 < (n : ℝ) - 1 := by linarith
  have hn1R : (n : ℝ) - 1 ≠ 0 := hn1pos.ne'
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhalf : 2 * (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hratio : (1 / 2 : ℝ) ≤ ((n : ℝ) - k) / ((n : ℝ) - 1) := by
    apply (le_div_iff₀ hn1pos).2
    nlinarith
  calc
    (k : ℝ) / (n : ℝ) / 2 = ((k : ℝ) / n) * (1 / 2) := by ring
    _ ≤ ((k : ℝ) / n) * (((n : ℝ) - k) / ((n : ℝ) - 1)) :=
      mul_le_mul_of_nonneg_left hratio (le_of_lt (div_pos hkR (by positivity)))
    _ = (k : ℝ) * (n - k : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) := by
      field_simp [hnR, hn1R]

/-- Swapping a `1` at `j` with a `0` at `i` adds the coefficient difference
`coeff i - coeff j` to Filmus's affine approximant. This is the coefficient covariance used in
the aggregate step of Lemma 4.1. -/
theorem binary_affine_transpose {n : ℕ} {κ : Fin 2 → ℕ} (coeff : Fin n → ℝ)
    (u : Multislice n 2 κ) {i j : Fin n} (hij : i ≠ j)
    (hj : u.val j = 1) (hi : u.val i = 0) :
    (∑ q : Fin n, coeff q * coordIndicator q 1 (transposeCoords j i u)) =
      (∑ q : Fin n, coeff q * coordIndicator q 1 u) + (coeff i - coeff j) := by
  classical
  let a : Fin n → Fin 2 → ℝ := fun q z => if z = 1 then coeff q else 0
  have heval (v : Multislice n 2 κ) :
      (∑ q : Fin n, coeff q * coordIndicator q 1 v) = ∑ q : Fin n, a q (v.val q) := by
    apply Finset.sum_congr rfl
    intro q _
    simp [a, coordIndicator, eq_comm]
  have hswap := coeffEval_sub_transpose a u (j1 := j) (j2 := i) (Ne.symm hij)
  rw [← heval u, ← heval (transposeCoords j i u)] at hswap
  simp [a, hj, hi] at hswap
  linarith

/-- Swapping two fixed coordinates is an involutive equivalence of a multislice. -/
def transposeCoordsEquiv {n c : ℕ} {κ : Fin c → ℕ} (i j : Fin n) :
    Multislice n c κ ≃ Multislice n c κ where
  toFun := transposeCoords i j
  invFun := transposeCoords i j
  left_inv := transposeCoords_transposeCoords i j
  right_inv := transposeCoords_transposeCoords i j

/-! ### Coordinate relabelling for the coefficient-isolation average -/

/-- Coordinate relabelling is an equivalence of a fixed multislice. -/
def permActionEquiv {n c : ℕ} {κ : Fin c → ℕ} (σ : Equiv.Perm (Fin n)) :
    Multislice n c κ ≃ Multislice n c κ where
  toFun := permAction σ
  invFun := permAction σ.symm
  left_inv := by
    intro u
    apply Subtype.ext
    funext j
    simp [permAction, Function.comp]
  right_inv := by
    intro u
    apply Subtype.ext
    funext j
    simp [permAction, Function.comp]

/-- Uniform averaging is invariant under coordinate relabelling. -/
theorem avg_permAction {n c : ℕ} {κ : Fin c → ℕ} (σ : Equiv.Perm (Fin n))
    (g : Multislice n c κ → ℝ) :
    Probability.avg (fun u => g (permAction σ u)) = Probability.avg g := by
  unfold Probability.avg
  rw [show (∑ u : Multislice n c κ, g (permAction σ u)) =
      ∑ u : Multislice n c κ, g u by
    exact (permActionEquiv σ).sum_comp g]

/-- The one-coordinate colour event has the same mass at every coordinate. -/
theorem coordColourEvent_avg_equiv {n c : ℕ} {κ : Fin c → ℕ}
    (j k : Fin n) (i : Fin c) :
    Probability.avg (fun u : Multislice n c κ =>
      if u.val j = i then (1 : ℝ) else 0) =
      Probability.avg (fun u : Multislice n c κ =>
        if u.val k = i then (1 : ℝ) else 0) := by
  by_cases h : j = k
  · subst k
    rfl
  · let target : Multislice n c κ → ℝ := fun u =>
      if u.val k = i then (1 : ℝ) else 0
    let source : Multislice n c κ → ℝ := fun u =>
      if u.val j = i then (1 : ℝ) else 0
    have hcomp : (fun u => target (permAction (Equiv.swap k j) u)) = source := by
      funext u
      simp [target, source, permAction]
    calc
      Probability.avg source = Probability.avg (fun u => target (permAction (Equiv.swap k j) u)) := by
        rw [hcomp]
      _ = Probability.avg target := avg_permAction (Equiv.swap k j) target

/-- Ordered two-coordinate colour events have the same mass after a coordinate relabelling. -/
theorem pairColourEvent_avg_equiv {n c : ℕ} {κ : Fin c → ℕ}
    (j1 j2 k1 k2 : Fin n) (hj : j1 ≠ j2) (hk : k1 ≠ k2) (i1 i2 : Fin c) :
    Probability.avg (fun u : Multislice n c κ =>
      if u.val j1 = i1 ∧ u.val j2 = i2 then (1 : ℝ) else 0) =
      Probability.avg (fun u : Multislice n c κ =>
        if u.val k1 = i1 ∧ u.val k2 = i2 then (1 : ℝ) else 0) := by
  let f : Fin 2 → Fin n := fun q => if q = 0 then k1 else k2
  let g : Fin 2 → Fin n := fun q => if q = 0 then j1 else j2
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hg : Function.Injective g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hσ0 : σ k1 = j1 := by simpa [f, g] using hσ 0
  have hσ1 : σ k2 = j2 := by
    have h := hσ 1
    simpa [f, g] using h
  let target : Multislice n c κ → ℝ := fun u =>
    if u.val k1 = i1 ∧ u.val k2 = i2 then (1 : ℝ) else 0
  let source : Multislice n c κ → ℝ := fun u =>
    if u.val j1 = i1 ∧ u.val j2 = i2 then (1 : ℝ) else 0
  have hcomp : (fun u => target (permAction σ u)) = source := by
    funext u
    simp [target, source, permAction, hσ0, hσ1]
  calc
    Probability.avg source = Probability.avg (fun u => target (permAction σ u)) := by rw [hcomp]
    _ = Probability.avg target := avg_permAction σ target

/-- **Filmus Lemma 4.1, coefficient-difference estimate.** Relative to a minimum coefficient,
every coefficient lies within squared distance `8ε/(k/n)` of either that coefficient or that
coefficient plus one. The proof averages the two-point Boolean-distance estimate over the exact
one-in/one-out fibre and uses transposition invariance of the uniform slice measure. -/
theorem filmus_coefficient_difference_bound {n k : ℕ} {κ : Fin 2 → ℕ}
    (hκ0 : κ 0 = n - k) (hκ1 : κ 1 = k) (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (f : Multislice n 2 κ → ℝ) (coeff : Fin n → ℝ) (ε : ℝ)
    (hf : IsBooleanFun f)
    (happrox : Probability.avg (fun u => (f u -
      ∑ q : Fin n, coeff q * coordIndicator q 1 u) ^ 2) ≤ ε) :
    ∃ j₀ : Fin n, ∀ i : Fin n,
      distToSet (coeff i - coeff j₀) ({0, 1} : Finset ℝ) ^ 2 ≤
        8 * ε / ((k : ℝ) / (n : ℝ)) := by
  classical
  have hn : 0 < n := by omega
  have hκsum : ∑ z : Fin 2, κ z = n := by
    rw [Fin.sum_univ_two, hκ0, hκ1]
    omega
  let : Nonempty (Multislice n 2 κ) := Multislice.nonempty hκsum
  let ell : Multislice n 2 κ → ℝ := fun u =>
    ∑ q : Fin n, coeff q * coordIndicator q 1 u
  let err : Multislice n 2 κ → ℝ := fun u =>
    distToSet (ell u) ({0, 1} : Finset ℝ) ^ 2
  have herr_le (u : Multislice n 2 κ) : err u ≤ (f u - ell u) ^ 2 := by
    dsimp [err]
    rw [distToSet_zero_one_sq]
    rcases hf u with hfu | hfu <;> rw [hfu] <;> split_ifs <;> nlinarith
  have havgErr : Probability.avg err ≤ ε := by
    apply le_trans (Probability.avg_le_avg herr_le)
    simpa only [ell] using happrox
  have havgApproxNonneg :
      0 ≤ Probability.avg (fun u => (f u - ell u) ^ 2) := by
    have h := Probability.avg_le_avg (f := fun _ : Multislice n 2 κ => 0)
      (g := fun u => (f u - ell u) ^ 2) (fun u => sq_nonneg (f u - ell u))
    simpa only [Probability.avg_const] using h
  have hε : 0 ≤ ε := le_trans havgApproxNonneg (by simpa only [ell] using happrox)
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min coeff
  refine ⟨j₀, ?_⟩
  intro i
  let δ : ℝ := coeff i - coeff j₀
  have hδ : 0 ≤ δ := sub_nonneg.mpr (hj₀ i)
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hp : 0 < (k : ℝ) / (n : ℝ) := div_pos hkR hnR
  by_cases hij : i = j₀
  · subst i
    rw [sub_self, distToSet_zero_one_sq]
    norm_num
    exact div_nonneg (mul_nonneg (by norm_num) hε) hp.le
  · have hprobExact := binary_one_zero_probability hκ0 hκ1 (by omega) (by omega)
      i j₀ hij
    have hprobLower := one_zero_probability_lower hk hkn
    let swapEquiv := transposeCoordsEquiv (κ := κ) j₀ i
    have havgSwap : Probability.avg (fun u => err (transposeCoords j₀ i u)) = Probability.avg err := by
      unfold Probability.avg
      rw [show (∑ u : Multislice n 2 κ, err (transposeCoords j₀ i u)) =
          ∑ u : Multislice n 2 κ, err u by
        have hsum := swapEquiv.sum_comp err
        dsimp [swapEquiv, transposeCoordsEquiv] at hsum
        exact hsum]
    have hpoint (u : Multislice n 2 κ) :
        (1 / 2 : ℝ) * distToSet δ ({0, 1} : Finset ℝ) ^ 2 *
            (if u.val j₀ = 1 ∧ u.val i = 0 then (1 : ℝ) else 0) ≤
          err u + err (transposeCoords j₀ i u) := by
      by_cases hevent : u.val j₀ = 1 ∧ u.val i = 0
      · rw [ite_eq_left hevent, mul_one]
        have htranspose := binary_affine_transpose coeff u hij hevent.1 hevent.2
        change (1 / 2 : ℝ) * distToSet δ ({0, 1} : Finset ℝ) ^ 2 ≤
          distToSet (ell u) ({0, 1} : Finset ℝ) ^ 2 +
            distToSet (ell (transposeCoords j₀ i u)) ({0, 1} : Finset ℝ) ^ 2
        rw [show ell (transposeCoords j₀ i u) = ell u + δ by
          simpa only [ell, δ] using htranspose]
        exact distToSet_add_sq_lower_bound (ell u) δ hδ
      · rw [ite_eq_right hevent, mul_zero]
        exact add_nonneg (sq_nonneg _) (sq_nonneg _)
    have haggregate := Probability.avg_le_avg hpoint
    rw [Probability.avg_mul_left, Probability.avg_add, havgSwap, hprobExact] at haggregate
    have haggregateUpper :
        (1 / 2 : ℝ) * distToSet δ ({0, 1} : Finset ℝ) ^ 2 *
            ((k : ℝ) / (n : ℝ) / 2) ≤ 2 * ε := by
      calc
        _ ≤ (1 / 2 : ℝ) * distToSet δ ({0, 1} : Finset ℝ) ^ 2 *
            ((k : ℝ) * (n - k : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) :=
          mul_le_mul_of_nonneg_left hprobLower
            (mul_nonneg (by norm_num) (sq_nonneg _))
        _ ≤ Probability.avg err + Probability.avg err := haggregate
        _ ≤ ε + ε := add_le_add havgErr havgErr
        _ = 2 * ε := by ring
    apply (le_div_iff₀ hp).2
    nlinarith

/-- **Filmus Lemma 4.1, two-cluster conclusion.** The coefficient vector splits into two clusters
whose centres differ by one, and the smaller cluster has at most `n/2` coordinates. -/
theorem filmus_coefficient_two_clusters {n k : ℕ} {κ : Fin 2 → ℕ}
    (hκ0 : κ 0 = n - k) (hκ1 : κ 1 = k) (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (f : Multislice n 2 κ → ℝ) (coeff : Fin n → ℝ) (ε : ℝ)
    (hf : IsBooleanFun f)
    (happrox : Probability.avg (fun u => (f u -
      ∑ q : Fin n, coeff q * coordIndicator q 1 u) ^ 2) ≤ ε) :
    ∃ (c d : ℝ) (S : Finset (Fin n)), |c - d| = 1 ∧ S.card ≤ n / 2 ∧
      (∀ i ∈ S, (coeff i - d) ^ 2 ≤ 8 * ε / ((k : ℝ) / (n : ℝ))) ∧
      (∀ i ∉ S, (coeff i - c) ^ 2 ≤ 8 * ε / ((k : ℝ) / (n : ℝ))) := by
  classical
  obtain ⟨j₀, hdist⟩ := filmus_coefficient_difference_bound
    hκ0 hκ1 hk hkn f coeff ε hf happrox
  let low : Finset (Fin n) := Finset.univ.filter
    (fun i => coeff i - coeff j₀ ≤ (1 / 2 : ℝ))
  have hlow (i : Fin n) (hi : i ∈ low) :
      (coeff i - coeff j₀) ^ 2 ≤ 8 * ε / ((k : ℝ) / (n : ℝ)) := by
    have hiδ : coeff i - coeff j₀ ≤ (1 / 2 : ℝ) := (Finset.mem_filter.mp hi).2
    have hiDist := hdist i
    rw [distToSet_zero_one_sq, ite_eq_left hiδ] at hiDist
    exact hiDist
  have hhigh (i : Fin n) (hi : i ∉ low) :
      (coeff i - (coeff j₀ + 1)) ^ 2 ≤ 8 * ε / ((k : ℝ) / (n : ℝ)) := by
    have hiδ : ¬coeff i - coeff j₀ ≤ (1 / 2 : ℝ) := by
      intro hle
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
    have hiDist := hdist i
    rw [distToSet_zero_one_sq, ite_eq_right hiδ] at hiDist
    convert hiDist using 1; ring
  by_cases hlowCard : low.card ≤ n / 2
  · refine ⟨coeff j₀ + 1, coeff j₀, low, ?_, hlowCard, ?_, ?_⟩
    · rw [show coeff j₀ + 1 - coeff j₀ = 1 by ring, abs_one]
    · exact hlow
    · exact hhigh
  · let high : Finset (Fin n) := Finset.univ \ low
    have hhighCard : high.card ≤ n / 2 := by
      dsimp [high]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ low), Finset.card_univ,
        Fintype.card_fin]
      omega
    refine ⟨coeff j₀, coeff j₀ + 1, high, ?_, hhighCard, ?_, ?_⟩
    · rw [show coeff j₀ - (coeff j₀ + 1) = -1 by ring, abs_neg, abs_one]
    · intro i hi
      apply hhigh i
      exact (Finset.mem_sdiff.mp hi).2
    · intro i hi
      apply hlow i
      simpa only [high, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hi

/-! ### Filmus Lemmas 4.2--4.3: the random subcube step -/

/-- Squared distance to a nonempty finite set is bounded by the squared distance to any member. -/
theorem distToSet_sq_le_sq_of_mem (x y : ℝ) (S : Finset ℝ) (hy : y ∈ S) :
    distToSet x S ^ 2 ≤ (x - y) ^ 2 := by
  have hnonneg : 0 ≤ distToSet x S := by
    unfold distToSet
    rw [dite_eq_left ⟨y, hy⟩]
    apply Finset.le_inf'
    intro z _
    exact abs_nonneg (x - z)
  have hle : distToSet x S ≤ |x - y| := by
    unfold distToSet
    rw [dite_eq_left ⟨y, hy⟩]
    exact Finset.inf'_le _ hy
  calc
    distToSet x S ^ 2 ≤ |x - y| ^ 2 := pow_le_pow_left₀ hnonneg hle 2
    _ = (x - y) ^ 2 := sq_abs (x - y)

/-- Squared distance to `{0,-1,1}`, split at the midpoints of consecutive elements. This exact
rounding identity is used in Filmus Lemma 4.6 after shifting the two coefficient clusters. -/
theorem distToSet_zero_pm_one_sq (x : ℝ) :
    distToSet x ({0, -1, 1} : Finset ℝ) ^ 2 =
      if x < -(1 / 2 : ℝ) then (x + 1) ^ 2
      else if x ≤ 1 / 2 then x ^ 2 else (x - 1) ^ 2 := by
  have hdist : distToSet x ({0, -1, 1} : Finset ℝ) =
      min (min |x| |x + 1|) |x - 1| := by
    simp [distToSet, min_assoc]
  rw [hdist]
  by_cases hxneg : x < -(1 / 2 : ℝ)
  · rw [ite_eq_left hxneg, min_eq_left]
    · rw [min_eq_right]
      · exact sq_abs (x + 1)
      · exact (sq_le_sq).mp (by nlinarith)
    · calc
        min |x| |x + 1| ≤ |x + 1| := min_le_right _ _
        _ ≤ |x - 1| := (sq_le_sq).mp (by nlinarith)
  · rw [ite_eq_right hxneg]
    by_cases hxpos : x ≤ 1 / 2
    · rw [ite_eq_left hxpos, min_eq_left]
      · rw [min_eq_left]
        · exact sq_abs x
        · exact (sq_le_sq).mp (by nlinarith)
      · calc
          min |x| |x + 1| ≤ |x| := min_le_left _ _
          _ ≤ |x - 1| := (sq_le_sq).mp (by nlinarith)
    · rw [ite_eq_right hxpos, min_eq_right]
      · exact sq_abs (x - 1)
      · apply le_min
        · exact (sq_le_sq).mp (by nlinarith)
        · exact (sq_le_sq).mp (by nlinarith)

/-- If translating a real number by `0` or `±1` lands within the central rounding cell, that
translate realizes its exact distance to `{0,-1,1}`. -/
theorem distToSet_zero_pm_one_sq_eq_shifted_sq (x z : ℝ)
    (hz : z = 0 ∨ z = 1 ∨ z = -1) (hsmall : |x + z| < 1 / 2) :
    distToSet x ({0, -1, 1} : Finset ℝ) ^ 2 = (x + z) ^ 2 := by
  rw [distToSet_zero_pm_one_sq]
  rcases hz with rfl | rfl | rfl
  · have hx := abs_lt.mp hsmall
    rw [ite_eq_right (by linarith), ite_eq_left (by linarith)]
    ring
  · have hx := abs_lt.mp hsmall
    rw [ite_eq_left (by linarith)]
  · have hx := abs_lt.mp hsmall
    rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
    ring

/-- Two Boolean-distance errors control the signed difference of their arguments. -/
theorem distToSet_sub_sq_lower_bound (a b : ℝ) :
    (1 / 2 : ℝ) * distToSet (a - b) ({0, -1, 1} : Finset ℝ) ^ 2 ≤
      distToSet a ({0, 1} : Finset ℝ) ^ 2 +
        distToSet b ({0, 1} : Finset ℝ) ^ 2 := by
  rw [distToSet_zero_pm_one_sq, distToSet_zero_one_sq, distToSet_zero_one_sq]
  split_ifs <;>
    nlinarith [sq_nonneg (a - b), sq_nonneg (a - b + 1), sq_nonneg (a - b - 1),
      sq_nonneg (a + b), sq_nonneg (a + b - 1), sq_nonneg (a + b - 2),
      sq_nonneg (a + b + 1), sq_nonneg a, sq_nonneg (a - 1), sq_nonneg b,
      sq_nonneg (b - 1)]

/-- On the nonnegative half-line, rounding to `{0,-1,1}` is the same as rounding to `{0,1}`. -/
theorem distToSet_nonneg_zero_pm_one_eq_zero_one (x : ℝ) (hx : 0 ≤ x) :
    distToSet x ({0, -1, 1} : Finset ℝ) ^ 2 =
      distToSet x ({0, 1} : Finset ℝ) ^ 2 := by
  rw [distToSet_zero_pm_one_sq, distToSet_zero_one_sq]
  split_ifs <;> nlinarith

/-- Filmus Lemma 4.12's all-pairs estimate: changing a coefficient difference by any correction
in `{0, ±1, ±2}` costs only a universal multiple of its squared distance to `{0, ±1}` plus a
universal bad-pair penalty. -/
theorem shifted_sq_le_distToSet_zero_pm_one_sq (x z : ℝ)
    (hz : z = -2 ∨ z = -1 ∨ z = 0 ∨ z = 1 ∨ z = 2) :
    (x + z) ^ 2 ≤ 16 * distToSet x ({0, -1, 1} : Finset ℝ) ^ 2 + 16 := by
  rw [distToSet_zero_pm_one_sq]
  rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    split_ifs with hneg hpos <;> nlinarith [sq_nonneg x, sq_nonneg (x - 1),
      sq_nonneg (x + 1)]

/-- **Classical FKN in the coefficient form used by Filmus Lemma 4.2.** A Boolean cube function
which is close to an affine function has its coordinate coefficients collectively close to
`{0,±1}`. This is the consequence of the classical FKN theorem used on every random subcube. -/
theorem classical_fkn_coefficient_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (m : ℕ) (f : Boolean.Cube.Ω (Fin m) → ℝ) (a₀ : ℝ) (a : Fin m → ℝ) (ε : ℝ),
        (∀ x, f x = 0 ∨ f x = 1) →
        Boolean.Cube.avg (fun x => (f x -
          (a₀ + ∑ i : Fin m, a i * if x i then 1 else 0)) ^ 2) ≤ ε →
        ∑ i : Fin m, distToSet (a i) ({0, -1, 1} : Finset ℝ) ^ 2 ≤ K * ε := by
  classical
  refine ⟨153624, by norm_num, ?_⟩
  intro m f a₀ a ε hf happrox
  let A : (Fin m → Bool) → Bool := fun x => decide (f x = 1)
  let c0 : ℝ := 1 - 2 * a₀ - ∑ i : Fin m, a i
  have hsign (x : Fin m → Bool) :
      PCP.Dinur.LongCode.boolSign A x = 1 - 2 * f x := by
    rcases hf x with hx | hx
    · norm_num [A, PCP.Dinur.LongCode.boolSign, hx,
        Boolean.CubeFourier.signOf]
    · norm_num [A, PCP.Dinur.LongCode.boolSign, hx,
        Boolean.CubeFourier.signOf]
  have haffine (x : Fin m → Bool) :
      PCP.Dinur.LongCode.affineWalsh c0 a x =
        1 - 2 * (a₀ + ∑ i : Fin m, a i * if x i then 1 else 0) := by
    have hcoord (i : Fin m) :
        Boolean.CubeFourier.chiB {i} x =
          1 - 2 * (if x i then (1 : ℝ) else 0) := by
      rw [Boolean.CubeFourier.chiB_apply]
      simp only [Finset.prod_singleton]
      cases x i <;> norm_num [Boolean.CubeFourier.signOf]
    have hsum :
        (∑ i : Fin m, a i *
          (1 - 2 * (if x i then (1 : ℝ) else 0))) =
          (∑ i : Fin m, a i) -
            2 * ∑ i : Fin m, a i * if x i then 1 else 0 := by
      calc
        (∑ i : Fin m, a i *
            (1 - 2 * (if x i then (1 : ℝ) else 0))) =
            ∑ i : Fin m, (a i - 2 * (a i * if x i then 1 else 0)) := by
              apply Finset.sum_congr rfl
              intro i _
              ring
        _ = (∑ i : Fin m, a i) -
            ∑ i : Fin m, 2 * (a i * if x i then 1 else 0) :=
              by
                exact Finset.sum_sub_distrib
                  (s := (Finset.univ : Finset (Fin m)))
                  (fun i => a i) (fun i => 2 * (a i * if x i then 1 else 0))
        _ = (∑ i : Fin m, a i) -
            2 * ∑ i : Fin m, a i * if x i then 1 else 0 := by
              rw [Finset.mul_sum]
    unfold PCP.Dinur.LongCode.affineWalsh
    simp_rw [hcoord]
    rw [hsum]
    unfold c0
    ring
  have herror :
      Boolean.CubeFourier.expect (fun x =>
        (PCP.Dinur.LongCode.boolSign A x -
          PCP.Dinur.LongCode.affineWalsh c0 a x) ^ 2) =
        4 * Boolean.Cube.avg (fun x => (f x -
          (a₀ + ∑ i : Fin m, a i * if x i then 1 else 0)) ^ 2) := by
    unfold Boolean.CubeFourier.expect Boolean.Cube.avg
    simp_rw [hsign, haffine]
    have hsum :
        (∑ x : Fin m → Bool,
          ((1 - 2 * f x) -
            (1 - 2 * (a₀ + ∑ i : Fin m, a i * if x i then 1 else 0))) ^ 2) =
          4 * ∑ x : Fin m → Bool, (f x -
            (a₀ + ∑ i : Fin m, a i * if x i then 1 else 0)) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [hsum]
    ring
  have hresidual :
      Boolean.CubeFourier.expect (fun x =>
        (PCP.Dinur.LongCode.boolSign A x -
          PCP.Dinur.LongCode.affineWalsh c0 a x) ^ 2) ≤ 4 * ε := by
    rw [herror]
    exact mul_le_mul_of_nonneg_left happrox (by norm_num)
  have hprojection :=
    PCP.Dinur.LongCode.expect_boolSign_sub_affineWalsh_sq A c0 a
  have hsingleton :
      (∑ i : Fin m,
        (PCP.Dinur.LongCode.boolCoeff A {i} - a i) ^ 2) ≤ 4 * ε := by
    rw [hprojection] at hresidual
    nlinarith [sq_nonneg (PCP.Dinur.LongCode.boolCoeff A ∅ - c0),
      PCP.Dinur.LongCode.deltaHi_nonneg A]
  have hdelta : PCP.Dinur.LongCode.deltaHi A ≤ 4 * ε := by
    rw [hprojection] at hresidual
    have hsumNonneg : 0 ≤ ∑ i : Fin m,
        (PCP.Dinur.LongCode.boolCoeff A {i} - a i) ^ 2 :=
      Finset.sum_nonneg (fun i _ => sq_nonneg _)
    nlinarith [sq_nonneg (PCP.Dinur.LongCode.boolCoeff A ∅ - c0)]
  obtain ⟨t, htvalue, ht⟩ :=
    PCP.Dinur.LongCode.fkn_singleton_coefficients_near_oneSpike A
  have htbound :
      (∑ i : Fin m, (PCP.Dinur.LongCode.boolCoeff A {i} - t i) ^ 2) ≤
        76808 * ε := by
    calc
      (∑ i : Fin m, (PCP.Dinur.LongCode.boolCoeff A {i} - t i) ^ 2) ≤
          19202 * PCP.Dinur.LongCode.deltaHi A := ht
      _ ≤ 19202 * (4 * ε) := mul_le_mul_of_nonneg_left hdelta (by norm_num)
      _ = 76808 * ε := by ring
  have hab :
      (∑ i : Fin m, (a i - PCP.Dinur.LongCode.boolCoeff A {i}) ^ 2) ≤ 4 * ε := by
    convert hsingleton using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hat : (∑ i : Fin m, (a i - t i) ^ 2) ≤ 153624 * ε := by
    calc
      (∑ i : Fin m, (a i - t i) ^ 2) ≤
          ∑ i : Fin m,
            (2 * (a i - PCP.Dinur.LongCode.boolCoeff A {i}) ^ 2 +
              2 * (PCP.Dinur.LongCode.boolCoeff A {i} - t i) ^ 2) := by
        apply Finset.sum_le_sum
        intro i _
        nlinarith [sq_nonneg ((a i - PCP.Dinur.LongCode.boolCoeff A {i}) -
          (PCP.Dinur.LongCode.boolCoeff A {i} - t i))]
      _ = 2 * (∑ i : Fin m,
            (a i - PCP.Dinur.LongCode.boolCoeff A {i}) ^ 2) +
          2 * (∑ i : Fin m,
            (PCP.Dinur.LongCode.boolCoeff A {i} - t i) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 153624 * ε := by nlinarith [hab, htbound]
  calc
    (∑ i : Fin m, distToSet (a i) ({0, -1, 1} : Finset ℝ) ^ 2) ≤
        ∑ i : Fin m, (a i - t i) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply distToSet_sq_le_sq_of_mem
      rcases htvalue i with hi | hi | hi
      · simp [hi]
      · simp [hi]
      · simp [hi]
    _ ≤ 153624 * ε := hat

/-- Uniform average over ordered pairs of distinct coordinates. -/
def avgDistinctPairs {n : ℕ} (φ : Fin n × Fin n → ℝ) : ℝ :=
  Probability.avgOn (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)) φ

/-- `avgDistinctPairs` is the uniform average over the subtype of ordered distinct pairs. -/
theorem avgDistinctPairs_eq_avg_distinctPair {n : ℕ} (hn : 1 < n)
    (φ : Fin n × Fin n → ℝ) :
    avgDistinctPairs φ = Probability.avg (fun p : DistinctPair n => φ p.val) := by
  classical
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  have hpairs : pairs.card ≠ 0 := by
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    apply Finset.card_ne_zero.mpr
    exact ⟨(i, j), by simp [pairs, i, j]⟩
  unfold avgDistinctPairs Probability.avgOn Probability.avg
  rw [dite_eq_right hpairs, Fintype.card_subtype]
  rw [← Finset.sum_subtype pairs (fun p => by simp [pairs]) φ]

/-! ### Filmus Lemma 4.4: slice variance of a linear form -/

/-- Variance is the squared L2 norm after subtracting the mean. -/
theorem slice_variance_eq_centered_norm {n k : ℕ} [Nonempty (Slice n k)]
    (r : Slice n k → ℝ) :
    variance r = l2NormSq (fun S => r S - Slice.mean r) := by
  unfold variance l2NormSq l2Inner
  rw [show (fun S : Slice n k =>
      (r S - Slice.mean r) * (r S - Slice.mean r)) =
      (fun S => r S * r S + ((-2 * Slice.mean r) * r S + (Slice.mean r) ^ 2)) by
    funext S
    ring]
  rw [Probability.avg_add, Probability.avg_add, Probability.avg_mul_left, Probability.avg_const]
  unfold Slice.mean
  ring

/-- **Corrected Filmus Lemma 4.4, unordered-sum form.** The variance of a linear form on the
`k`-slice is the exact complete pairwise coefficient mass. The published proof has the same
downstream inequality but prints an incorrect intermediate factor; see `Slice/FKN/ERRATA.md` (E219).
-/
theorem filmus_slice_variance_eq_pairwise_sum {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (d : Fin n → ℝ) :
    variance (fun S : Slice n k =>
      ∑ i : Fin n, d i * Slice.coordIndicator i S) =
      ((k : ℝ) * (n - k : ℝ) / ((n : ℝ) ^ 2 * (n - 1 : ℝ))) *
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (d i - d j) ^ 2 else 0 := by
  classical
  let dBar : ℝ := (∑ i : Fin n, d i) / (n : ℝ)
  let dc : Fin n → ℝ := fun i => d i - dBar
  let r : Slice n k → ℝ := fun S =>
    ∑ i : Fin n, d i * Slice.coordIndicator i S
  let u : Slice n k → ℝ := fun S =>
    ∑ i : Fin n, dc i * Slice.centeredCoordIndicator i S
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos (by omega))
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hdcSum : ∑ i : Fin n, dc i = 0 := by
    dsimp [dc, dBar]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR]
    ring
  have hmean : Slice.mean r = (k : ℝ) / (n : ℝ) * ∑ i : Fin n, d i := by
    unfold Slice.mean r
    rw [Probability.avg_sum_comm]
    simp_rw [Probability.avg_mul_left]
    have hcoord (i : Fin n) :
        Probability.avg (Slice.coordIndicator (n := n) (m := k) i) = (k : ℝ) / (n : ℝ) := by
      simpa only [Slice.mean] using
        (mean_coordIndicator (n := n) (m := k) (by omega) (by omega) i)
    simp_rw [hcoord]
    rw [← Finset.sum_mul]
    ring
  have hcenter (S : Slice n k) : r S - Slice.mean r = u S := by
    have hsplit :
        (∑ i : Fin n, dc i * Slice.centeredCoordIndicator i S) =
          (∑ i : Fin n, d i * Slice.centeredCoordIndicator i S) -
            dBar * ∑ i : Fin n, Slice.centeredCoordIndicator i S := by
      dsimp [dc]
      calc
        (∑ i : Fin n, (d i - dBar) * Slice.centeredCoordIndicator i S) =
            ∑ i : Fin n, (d i * Slice.centeredCoordIndicator i S -
              dBar * Slice.centeredCoordIndicator i S) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have huncenter :
        (∑ i : Fin n, d i * Slice.centeredCoordIndicator i S) =
          r S - (k : ℝ) / (n : ℝ) * ∑ i : Fin n, d i := by
      dsimp [r]
      unfold Slice.centeredCoordIndicator
      calc
        (∑ i : Fin n, d i * (Slice.coordIndicator i S - (k : ℝ) / (n : ℝ))) =
            ∑ i : Fin n, (d i * Slice.coordIndicator i S -
              d i * ((k : ℝ) / (n : ℝ))) := by
          apply Finset.sum_congr rfl
          intro i _
          ring
        _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
          ring
    dsimp [u]
    rw [hmean, ← huncenter, hsplit, Slice.sum_centeredCoordIndicator_eq_zero,
      mul_zero, sub_zero]
  have hdcSq :
      (∑ i : Fin n, dc i ^ 2) =
        (∑ i : Fin n, d i ^ 2) - (∑ i : Fin n, d i) ^ 2 / (n : ℝ) := by
    calc
      (∑ i : Fin n, dc i ^ 2) =
          ∑ i : Fin n, (d i ^ 2 - 2 * d i * dBar + dBar ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [dc]
        ring
      _ = (∑ i : Fin n, d i ^ 2) - 2 * dBar * (∑ i : Fin n, d i) +
          (n : ℝ) * dBar ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (∑ i : Fin n, 2 * d i * dBar) =
            2 * dBar * ∑ i : Fin n, d i by
          rw [show (∑ i : Fin n, 2 * d i * dBar) =
              ∑ i : Fin n, (2 * dBar) * d i by
            apply Finset.sum_congr rfl
            intro i _
            ring,
            ← Finset.mul_sum]]
      _ = (∑ i : Fin n, d i ^ 2) - (∑ i : Fin n, d i) ^ 2 / (n : ℝ) := by
        dsimp [dBar]
        field_simp [hnR]
        ring
  have hpair :
      (∑ i : Fin n, ∑ j : Fin n, if i < j then (d i - d j) ^ 2 else 0) =
        (n : ℝ) * ∑ i : Fin n, dc i ^ 2 := by
    rw [Slice.sum_pairwise_diff_sq, hdcSq]
    field_simp [hnR]
  have hnorm :
      l2NormSq u =
        ((k : ℝ) * (n - k : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) *
          ∑ i : Fin n, dc i ^ 2 := by
    exact Slice.span_centeredCoord_norm_formula (by omega) (by omega) dc u hdcSum (by
      intro S
      rfl)
  change variance r = _
  rw [slice_variance_eq_centered_norm]
  have hfun : (fun S : Slice n k => r S - Slice.mean r) = u := by
    funext S
    exact hcenter S
  rw [hfun, hnorm, hpair]
  field_simp [hnR, hn1R]

/-- There are exactly `n(n-1)` ordered pairs of distinct coordinates. -/
theorem card_distinctPairs {n : ℕ} :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)).card =
      n * (n - 1) := by
  rw [show (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) =
      (Finset.univ : Finset (Fin n)).offDiag by
    ext p
    simp]
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]

/-- The ordered distinct-pair sum of squared differences is twice the unordered sum. -/
theorem sum_distinctPairs_sq_eq_two_mul_sum_lt {n : ℕ} (d : Fin n → ℝ) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2),
        (d p.1 - d p.2) ^ 2 =
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then (d i - d j) ^ 2 else 0 := by
  rw [Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  have hsplit (i j : Fin n) :
      (if i ≠ j then (d i - d j) ^ 2 else 0) =
        (if i < j then (d i - d j) ^ 2 else 0) +
          (if j < i then (d i - d j) ^ 2 else 0) := by
    rcases lt_trichotomy i j with hij | hij | hji
    · simp [hij, ne_of_lt hij, not_lt.mpr hij.le]
    · subst j
      simp
    · simp [hji, ne_of_gt hji, not_lt.mpr hji.le]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hlower :
      (∑ i : Fin n, ∑ j : Fin n, if j < i then (d i - d j) ^ 2 else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then (d i - d j) ^ 2 else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp [hij]
      ring
    · simp [hij]
  rw [hlower]
  ring

/-- Uniform ordered-pair form of the complete squared coefficient mass. -/
theorem avgDistinctPairs_sq_eq_two_mul_sum_lt_div {n : ℕ} (hn : 1 < n)
    (d : Fin n → ℝ) :
    avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) =
      (2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then (d i - d j) ^ 2 else 0) /
        ((n : ℝ) * (n - 1 : ℝ)) := by
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  have hcard : pairs.card = n * (n - 1) := card_distinctPairs
  have hcardNe : pairs.card ≠ 0 := by
    rw [hcard]
    exact Nat.mul_ne_zero (by omega) (by omega)
  unfold avgDistinctPairs Probability.avgOn
  rw [dite_eq_right hcardNe, sum_distinctPairs_sq_eq_two_mul_sum_lt, hcard, Nat.cast_mul,
    Nat.cast_sub (by omega : 1 ≤ n)]
  norm_num

/-- **Corrected Filmus Lemma 4.4, ordered-average form.** -/
theorem filmus_slice_variance_eq_avgDistinctPairs {n k : ℕ} (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) (d : Fin n → ℝ) :
    variance (fun S : Slice n k =>
      ∑ i : Fin n, d i * Slice.coordIndicator i S) =
      ((k : ℝ) * (n - k : ℝ) / (2 * (n : ℝ))) *
        avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) := by
  rw [filmus_slice_variance_eq_pairwise_sum hk hkn,
    avgDistinctPairs_sq_eq_two_mul_sum_lt_div (by omega : 1 < n)]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hn1R : (n : ℝ) - 1 ≠ 0 := by
    have : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    linarith
  field_simp [hnR, hn1R]

/-- **Filmus Lemma 4.4, variance bound.** This is the inequality used by Corollary 4.5. -/
theorem filmus_slice_variance_le_avgDistinctPairs {n k : ℕ} (hk : 2 ≤ k)
    (hkn : 2 * k ≤ n) (d : Fin n → ℝ) :
    variance (fun S : Slice n k =>
      ∑ i : Fin n, d i * Slice.coordIndicator i S) ≤
      (k : ℝ) * avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) := by
  rw [filmus_slice_variance_eq_avgDistinctPairs hk hkn]
  have havgNonneg :
      0 ≤ avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) := by
    rw [avgDistinctPairs_sq_eq_two_mul_sum_lt_div (by omega : 1 < n)]
    have hnPos' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1Pos : 0 < (n : ℝ) - 1 := by
      have : 1 < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      linarith
    positivity
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hfactor :
      (k : ℝ) * (n - k : ℝ) / (2 * (n : ℝ)) ≤ (k : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))).2
    have hkNonneg : (0 : ℝ) ≤ (k : ℝ) := by positivity
    have hnkLe : (n : ℝ) - (k : ℝ) ≤ (n : ℝ) := by linarith
    nlinarith
  exact mul_le_mul_of_nonneg_right hfactor havgNonneg

/-- **Filmus Lemma 4.12, coefficient-partition step.** Choosing a coordinate of minimum
three-shift error partitions the coefficients into the `+1`, `-1`, and `0` clusters and a small
remainder. After removing the signed clusters, the complete corrected pairwise variance stays
controlled, while the two oppositely signed clusters cannot both be large. -/
theorem filmus_signed_coefficient_partition {n : ℕ} (hn : 2 ≤ n) (coeff : Fin n → ℝ) :
    ∃ (Splus Sminus : Finset (Fin n)) (d : Fin n → ℝ),
      Disjoint Splus Sminus ∧
      (Splus.card : ℝ) / (n : ℝ) * ((Sminus.card : ℝ) / (n : ℝ)) ≤
        4 * avgDistinctPairs (fun p =>
          distToSet (coeff p.1 - coeff p.2) ({0, -1, 1} : Finset ℝ) ^ 2) ∧
      avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) ≤
        656 * avgDistinctPairs (fun p =>
          distToSet (coeff p.1 - coeff p.2) ({0, -1, 1} : Finset ℝ) ^ 2) ∧
      ∀ i, coeff i - d i = if i ∈ Splus then 1 else if i ∈ Sminus then -1 else 0 := by
  classical
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2)
  let q : Fin n × Fin n → ℝ := fun p =>
    distToSet (coeff p.1 - coeff p.2) ({0, -1, 1} : Finset ℝ) ^ 2
  let total : ℝ := ∑ p ∈ pairs, q p
  let row : Fin n → ℝ := fun i => ∑ j : Fin n, q (j, i)
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hqNonneg (p : Fin n × Fin n) : 0 ≤ q p := sq_nonneg _
  have hqDiag (i : Fin n) : q (i, i) = 0 := by
    simp [q, distToSet_zero_pm_one_sq]
  have hpairsCard : pairs.card = n * (n - 1) := by
    simpa only [pairs] using (card_distinctPairs (n := n))
  have hpairsNe : pairs.card ≠ 0 := by
    rw [hpairsCard]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have havgQ : avgDistinctPairs q = total / ((n : ℝ) * (n - 1 : ℝ)) := by
    unfold avgDistinctPairs Probability.avgOn
    rw [dite_eq_right hpairsNe, hpairsCard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    simp only [total, pairs, Nat.cast_one]
  have hrowsTotal : ∑ i : Fin n, row i = total := by
    calc
      (∑ i : Fin n, row i) = ∑ p : Fin n × Fin n, q p := by
        simp only [row, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
      _ = ∑ p : Fin n × Fin n, if p.1 ≠ p.2 then q p else 0 := by
        apply Finset.sum_congr rfl
        rintro ⟨i, j⟩ _
        by_cases hp : i = j
        · rw [ite_eq_right (not_ne_iff.mpr hp)]
          subst j
          exact hqDiag i
        · rw [ite_eq_left hp]
      _ = total := by
        rw [← Finset.sum_filter]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min row
  have hrowBound : (n : ℝ) * row i₀ ≤ total := by
    calc
      (n : ℝ) * row i₀ = ∑ i : Fin n, row i₀ := by simp
      _ ≤ ∑ i : Fin n, row i := Finset.sum_le_sum (fun i _ => hi₀ i)
      _ = total := hrowsTotal
  let Splus : Finset (Fin n) := Finset.univ.filter
    (fun i => |coeff i - coeff i₀ - 1| < (1 / 4 : ℝ))
  let Sminus : Finset (Fin n) := Finset.univ.filter
    (fun i => |coeff i - coeff i₀ + 1| < (1 / 4 : ℝ))
  let Szero : Finset (Fin n) := Finset.univ.filter
    (fun i => |coeff i - coeff i₀| < (1 / 4 : ℝ))
  let R : Finset (Fin n) := Finset.univ \ (Splus ∪ Sminus ∪ Szero)
  have hdisjoint : Disjoint Splus Sminus := by
    rw [Finset.disjoint_left]
    intro i hiPlus hiMinus
    have hp := abs_lt.mp (Finset.mem_filter.mp hiPlus).2
    have hm := abs_lt.mp (Finset.mem_filter.mp hiMinus).2
    nlinarith
  have hRlower (i : Fin n) (hiR : i ∈ R) : (1 / 16 : ℝ) ≤ q (i, i₀) := by
    have hiUnion : i ∉ Splus ∪ Sminus ∪ Szero := (Finset.mem_sdiff.mp hiR).2
    have hiPlus : i ∉ Splus := by
      intro hi
      exact hiUnion (by simp [hi])
    have hiMinus : i ∉ Sminus := by
      intro hi
      exact hiUnion (by simp [hi])
    have hiZero : i ∉ Szero := by
      intro hi
      exact hiUnion (by simp [hi])
    have hp : (1 / 4 : ℝ) ≤ |coeff i - coeff i₀ - 1| := by
      simpa only [Splus, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hiPlus
    have hm : (1 / 4 : ℝ) ≤ |coeff i - coeff i₀ + 1| := by
      simpa only [Sminus, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hiMinus
    have hz : (1 / 4 : ℝ) ≤ |coeff i - coeff i₀| := by
      simpa only [Szero, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hiZero
    dsimp only [q]
    rw [distToSet_zero_pm_one_sq]
    split_ifs with hneg hpos <;>
      nlinarith [sq_abs (coeff i - coeff i₀), sq_abs (coeff i - coeff i₀ - 1),
        sq_abs (coeff i - coeff i₀ + 1)]
  have hRsum : (R.card : ℝ) / 16 ≤ row i₀ := by
    calc
      (R.card : ℝ) / 16 = ∑ i ∈ R, (1 / 16 : ℝ) := by simp; ring
      _ ≤ ∑ i ∈ R, q (i, i₀) := Finset.sum_le_sum (fun i hi => hRlower i hi)
      _ ≤ ∑ i : Fin n, q (i, i₀) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R)
          (fun i _ _ => hqNonneg (i, i₀))
      _ = row i₀ := rfl
  have hRcount : (n : ℝ) * (R.card : ℝ) ≤ 16 * total := by
    nlinarith
  have hcrossLower (i j : Fin n) (hi : i ∈ Splus) (hj : j ∈ Sminus) :
      (1 / 4 : ℝ) ≤ q (i, j) := by
    have hp := abs_lt.mp (Finset.mem_filter.mp hi).2
    have hm := abs_lt.mp (Finset.mem_filter.mp hj).2
    have hdiff : (1 : ℝ) < coeff i - coeff j := by nlinarith
    dsimp only [q]
    rw [distToSet_zero_pm_one_sq, ite_eq_right (by nlinarith), ite_eq_right (by nlinarith)]
    nlinarith
  have hcrossSum : (Splus.card : ℝ) * (Sminus.card : ℝ) / 4 ≤ total := by
    let cross := Splus.product Sminus
    have hcrossSub : cross ⊆ pairs := by
      intro p hp
      obtain ⟨hpPlus, hpMinus⟩ := Finset.mem_product.mp hp
      have hne : p.1 ≠ p.2 := by
        intro heq
        exact (Finset.disjoint_left.mp hdisjoint) hpPlus (by simpa [heq] using hpMinus)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩
    calc
      (Splus.card : ℝ) * (Sminus.card : ℝ) / 4 =
          ∑ p ∈ cross, (1 / 4 : ℝ) := by
        simp [cross, Finset.card_product]
        ring
      _ ≤ ∑ p ∈ cross, q p := Finset.sum_le_sum (fun p hp =>
        hcrossLower p.1 p.2 (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2)
      _ ≤ ∑ p ∈ pairs, q p :=
        Finset.sum_le_sum_of_subset_of_nonneg hcrossSub (fun p _ _ => hqNonneg p)
      _ = total := rfl
  have hdisjointPlusZero : Disjoint Splus Szero := by
    rw [Finset.disjoint_left]
    intro i hiPlus hiZero
    have hp := abs_lt.mp (Finset.mem_filter.mp hiPlus).2
    have hz := abs_lt.mp (Finset.mem_filter.mp hiZero).2
    nlinarith
  have hdisjointMinusZero : Disjoint Sminus Szero := by
    rw [Finset.disjoint_left]
    intro i hiMinus hiZero
    have hm := abs_lt.mp (Finset.mem_filter.mp hiMinus).2
    have hz := abs_lt.mp (Finset.mem_filter.mp hiZero).2
    nlinarith
  let shift : Fin n → ℝ := fun i => if i ∈ Splus then 1 else if i ∈ Sminus then -1 else 0
  let d : Fin n → ℝ := fun i => coeff i - shift i
  have hcorrection (i : Fin n) :
      coeff i - d i = if i ∈ Splus then 1 else if i ∈ Sminus then -1 else 0 := by
    dsimp [d, shift]
    ring
  have hnear (i : Fin n) (hiR : i ∉ R) : |d i - coeff i₀| < (1 / 4 : ℝ) := by
    have hiUnion : i ∈ Splus ∪ Sminus ∪ Szero := by
      simpa only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using hiR
    rcases Finset.mem_union.mp hiUnion with hiPM | hiZero
    · rcases Finset.mem_union.mp hiPM with hiPlus | hiMinus
      · have hp := (Finset.mem_filter.mp hiPlus).2
        convert hp using 1 ; simp [d, shift, hiPlus] ; ring_nf
      · have hiPlus : i ∉ Splus := by
          intro hp
          exact (Finset.disjoint_left.mp hdisjoint) hp hiMinus
        have hm := (Finset.mem_filter.mp hiMinus).2
        convert hm using 1 ; simp [d, shift, hiPlus, hiMinus] ; ring_nf
    · have hiPlus : i ∉ Splus := by
        intro hp
        exact (Finset.disjoint_left.mp hdisjointPlusZero) hp hiZero
      have hiMinus : i ∉ Sminus := by
        intro hm
        exact (Finset.disjoint_left.mp hdisjointMinusZero) hm hiZero
      have hz := (Finset.mem_filter.mp hiZero).2
      simpa [d, shift, hiPlus, hiMinus] using hz
  let bad : Finset (Fin n × Fin n) :=
    R.product Finset.univ ∪ Finset.univ.product R ∪
      Splus.product Sminus ∪ Sminus.product Splus
  have hgoodEq (p : Fin n × Fin n) (hpBad : p ∉ bad) :
      (d p.1 - d p.2) ^ 2 = q p := by
    have hpParts : p.1 ∉ R ∧ p.2 ∉ R ∧
        ¬(p.1 ∈ Splus ∧ p.2 ∈ Sminus) ∧
        ¬(p.1 ∈ Sminus ∧ p.2 ∈ Splus) := by
      have hiR : p.1 ∉ R := by
        intro hi
        apply hpBad
        simp [bad, hi]
      have hjR : p.2 ∉ R := by
        intro hj
        apply hpBad
        simp [bad, hj]
      have hcrossPM : ¬(p.1 ∈ Splus ∧ p.2 ∈ Sminus) := by
        rintro ⟨hi, hj⟩
        apply hpBad
        simp [bad, hi, hj]
      have hcrossMP : ¬(p.1 ∈ Sminus ∧ p.2 ∈ Splus) := by
        rintro ⟨hi, hj⟩
        apply hpBad
        simp [bad, hi, hj]
      exact ⟨hiR, hjR, hcrossPM, hcrossMP⟩
    have hsmall : |d p.1 - d p.2| < (1 / 2 : ℝ) := by
      calc
        |d p.1 - d p.2| = |(d p.1 - coeff i₀) - (d p.2 - coeff i₀)| := by ring_nf
        _ ≤ |d p.1 - coeff i₀| + |d p.2 - coeff i₀| := abs_sub _ _
        _ < 1 / 2 := by linarith [hnear p.1 hpParts.1, hnear p.2 hpParts.2.1]
    have hz :
        shift p.2 - shift p.1 = 0 ∨ shift p.2 - shift p.1 = 1 ∨
          shift p.2 - shift p.1 = -1 := by
      have hnotBoth (i : Fin n) : ¬(i ∈ Splus ∧ i ∈ Sminus) := by
        rintro ⟨hiPlus, hiMinus⟩
        exact (Finset.disjoint_left.mp hdisjoint) hiPlus hiMinus
      by_cases hiPlus : p.1 ∈ Splus <;> by_cases hiMinus : p.1 ∈ Sminus <;>
        by_cases hjPlus : p.2 ∈ Splus <;> by_cases hjMinus : p.2 ∈ Sminus <;>
        simp_all [shift]
    have hsmall' :
        |(coeff p.1 - coeff p.2) + (shift p.2 - shift p.1)| < (1 / 2 : ℝ) := by
      convert hsmall using 1 ; simp [d] ; ring_nf
    have hdist := distToSet_zero_pm_one_sq_eq_shifted_sq
      (coeff p.1 - coeff p.2) (shift p.2 - shift p.1) hz hsmall'
    calc
      (d p.1 - d p.2) ^ 2 =
          ((coeff p.1 - coeff p.2) + (shift p.2 - shift p.1)) ^ 2 := by
        dsimp [d]
        ring
      _ = q p := by simpa [q] using hdist.symm
  have hshiftFive (i j : Fin n) :
      shift j - shift i = -2 ∨ shift j - shift i = -1 ∨ shift j - shift i = 0 ∨
        shift j - shift i = 1 ∨ shift j - shift i = 2 := by
    have hshiftValue (a : Fin n) : shift a = -1 ∨ shift a = 0 ∨ shift a = 1 := by
      by_cases haPlus : a ∈ Splus
      · exact Or.inr (Or.inr (by simp [shift, haPlus]))
      · by_cases haMinus : a ∈ Sminus
        · exact Or.inl (by simp [shift, haPlus, haMinus])
        · exact Or.inr (Or.inl (by simp [shift, haPlus, haMinus]))
    rcases hshiftValue i with hi | hi | hi <;>
      rcases hshiftValue j with hj | hj | hj <;> rw [hi, hj] <;> norm_num
  have hpairPoint (p : Fin n × Fin n) :
      (d p.1 - d p.2) ^ 2 ≤ 16 * q p + 16 * (if p ∈ bad then (1 : ℝ) else 0) := by
    by_cases hpBad : p ∈ bad
    · rw [ite_eq_left hpBad, mul_one]
      have hbound := shifted_sq_le_distToSet_zero_pm_one_sq
        (coeff p.1 - coeff p.2) (shift p.2 - shift p.1) (hshiftFive p.1 p.2)
      convert hbound using 1 ; simp only [d] ; ring
    · rw [ite_eq_right hpBad, mul_zero, add_zero, hgoodEq p hpBad]
      nlinarith [hqNonneg p]
  have hbadCard : bad.card ≤
      2 * n * R.card + 2 * Splus.card * Sminus.card := by
    let A := R.product (Finset.univ : Finset (Fin n))
    let B := (Finset.univ : Finset (Fin n)).product R
    let C := Splus.product Sminus
    let D := Sminus.product Splus
    have hAB := Finset.card_union_le A B
    have hABC := Finset.card_union_le (A ∪ B) C
    have hABCD := Finset.card_union_le (A ∪ B ∪ C) D
    have hA : A.card = R.card * n := by simp [A]
    have hB : B.card = n * R.card := by simp [B]
    have hC : C.card = Splus.card * Sminus.card := by simp [C]
    have hD : D.card = Sminus.card * Splus.card := by simp [D]
    have hABC' : (A ∪ B ∪ C).card ≤ A.card + B.card + C.card := by
      calc
        (A ∪ B ∪ C).card ≤ (A ∪ B).card + C.card := hABC
        _ ≤ (A.card + B.card) + C.card := Nat.add_le_add_right hAB C.card
    have hfour : bad.card ≤ A.card + B.card + C.card + D.card := by
      calc
        bad.card = (A ∪ B ∪ C ∪ D).card := rfl
        _ ≤ (A ∪ B ∪ C).card + D.card := hABCD
        _ ≤ (A.card + B.card + C.card) + D.card :=
          Nat.add_le_add_right hABC' D.card
    calc
      bad.card ≤ A.card + B.card + C.card + D.card := hfour
      _ = 2 * n * R.card + 2 * Splus.card * Sminus.card := by
        rw [hA, hB, hC, hD]
        ring
  have hbadSum :
      (∑ p ∈ pairs, if p ∈ bad then (1 : ℝ) else 0) ≤ 40 * total := by
    have hfilterSub : pairs.filter (fun p => p ∈ bad) ⊆ bad := by
      intro p hp
      exact (Finset.mem_filter.mp hp).2
    have hcardFilter : (pairs.filter (fun p => p ∈ bad)).card ≤ bad.card :=
      Finset.card_le_card hfilterSub
    have hcount :
        (∑ p ∈ pairs, if p ∈ bad then (1 : ℝ) else 0) =
          ((pairs.filter (fun p => p ∈ bad)).card : ℝ) := by
      rw [← Finset.sum_filter]
      simp
    rw [hcount]
    have hcardFilterR :
        ((pairs.filter (fun p => p ∈ bad)).card : ℝ) ≤ (bad.card : ℝ) := by
      exact_mod_cast hcardFilter
    have hbadCardR : (bad.card : ℝ) ≤
        2 * (n : ℝ) * (R.card : ℝ) +
          2 * (Splus.card : ℝ) * (Sminus.card : ℝ) := by
      exact_mod_cast hbadCard
    nlinarith
  have htotalD :
      (∑ p ∈ pairs, (d p.1 - d p.2) ^ 2) ≤ 656 * total := by
    calc
      (∑ p ∈ pairs, (d p.1 - d p.2) ^ 2) ≤
          ∑ p ∈ pairs, (16 * q p + 16 * (if p ∈ bad then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum (fun p _ => hpairPoint p)
      _ = 16 * total + 16 * (∑ p ∈ pairs, if p ∈ bad then (1 : ℝ) else 0) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 656 * total := by nlinarith
  have htotalNonneg : 0 ≤ total := by
    exact Finset.sum_nonneg (fun p _ => hqNonneg p)
  have havgD : avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) =
      (∑ p ∈ pairs, (d p.1 - d p.2) ^ 2) /
        ((n : ℝ) * (n - 1 : ℝ)) := by
    unfold avgDistinctPairs Probability.avgOn
    rw [dite_eq_right hpairsNe, hpairsCard, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]
    simp only [pairs, Nat.cast_one]
  have hnR : 0 < (n : ℝ) := by
    exact_mod_cast (by omega : 0 < n)
  have hnOneR : 0 < (n : ℝ) - 1 := by
    have hnOne : (1 : ℝ) < n := by
      exact_mod_cast (by omega : 1 < n)
    linarith
  have hden : 0 < (n : ℝ) * (n - 1 : ℝ) := mul_pos hnR hnOneR
  have havgDBound : avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) ≤
      656 * avgDistinctPairs q := by
    rw [havgD, havgQ]
    calc
      (∑ p ∈ pairs, (d p.1 - d p.2) ^ 2) / ((n : ℝ) * (n - 1 : ℝ)) ≤
          (656 * total) / ((n : ℝ) * (n - 1 : ℝ)) :=
        div_le_div_of_nonneg_right htotalD hden.le
      _ = 656 * (total / ((n : ℝ) * (n - 1 : ℝ))) := by ring
  have hproduct :
      (Splus.card : ℝ) / (n : ℝ) * ((Sminus.card : ℝ) / (n : ℝ)) ≤
        4 * avgDistinctPairs q := by
    rw [havgQ]
    have hcross : (Splus.card : ℝ) * (Sminus.card : ℝ) ≤ 4 * total := by
      nlinarith
    calc
      (Splus.card : ℝ) / (n : ℝ) * ((Sminus.card : ℝ) / (n : ℝ)) =
          ((Splus.card : ℝ) * (Sminus.card : ℝ)) / ((n : ℝ) * n) := by ring
      _ ≤ (4 * total) / ((n : ℝ) * n) :=
        div_le_div_of_nonneg_right hcross (mul_pos hnR hnR).le
      _ ≤ (4 * total) / ((n : ℝ) * (n - 1 : ℝ)) := by
        have hdenLe : (n : ℝ) * (n - 1 : ℝ) ≤ (n : ℝ) * n :=
          mul_le_mul_of_nonneg_left (by linarith) hnR.le
        apply div_le_div_of_nonneg_left
        · positivity
        · exact mul_pos hnR hnOneR
        · exact hdenLe
      _ = 4 * (total / ((n : ℝ) * (n - 1 : ℝ))) := by ring
  refine ⟨Splus, Sminus, d, hdisjoint, hproduct, havgDBound, hcorrection⟩

/-- **Filmus Lemma 4.3.** Restricting to a uniformly random `k`-dimensional subcube and applying
classical FKN gives a dimension-free aggregate bound for all coefficient differences. -/
theorem filmus_random_subcube_pairwise_bound :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k →
        2 ≤ k → 2 * k ≤ n →
        ∀ (f : Multislice n 2 κ → ℝ) (coeff : Fin n → ℝ) (ε : ℝ), IsBooleanFun f →
          Probability.avg (fun u => (f u -
            ∑ j : Fin n, coeff j * coordIndicator j 1 u) ^ 2) ≤ ε →
          (k : ℝ) * avgDistinctPairs (fun p =>
            distToSet (coeff p.1 - coeff p.2) ({0, -1, 1} : Finset ℝ) ^ 2) ≤ K * ε := by
  classical
  obtain ⟨K, hK, hclassical⟩ := classical_fkn_coefficient_bound
  refine ⟨K, hK, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox
  have hkk : k + k ≤ n := by omega
  let e := binaryMultisliceEquivSlice hκ0 hκ1
  let cubePoint (sigma : Equiv.Perm (Fin n)) (x : Fin k → Bool) : Multislice n 2 κ :=
    e.symm (randomSubcubeSlice hkk sigma x)
  let cubeFun (sigma : Equiv.Perm (Fin n)) : Boolean.Cube.Ω (Fin k) → ℝ :=
    fun x => f (cubePoint sigma x)
  let cubeConst (sigma : Equiv.Perm (Fin n)) : ℝ :=
    ∑ r : Fin k, coeff (sigma (randomSubcubeRightIndex hkk r))
  let cubeCoeff (sigma : Equiv.Perm (Fin n)) (r : Fin k) : ℝ :=
    coeff (sigma (randomSubcubeLeftIndex hkk r)) -
      coeff (sigma (randomSubcubeRightIndex hkk r))
  let cubeError (sigma : Equiv.Perm (Fin n)) : ℝ :=
    Boolean.Cube.avg (fun x => (cubeFun sigma x -
      (cubeConst sigma + ∑ r : Fin k, cubeCoeff sigma r * if x r then 1 else 0)) ^ 2)
  have hrestrictedAffine (sigma : Equiv.Perm (Fin n)) (x : Fin k → Bool) :
      (∑ j : Fin n, coeff j * coordIndicator j 1 (cubePoint sigma x)) =
        cubeConst sigma + ∑ r : Fin k, cubeCoeff sigma r * if x r then 1 else 0 := by
    rw [show cubePoint sigma x = e.symm (randomSubcubeSlice hkk sigma x) from rfl]
    unfold e
    rw [sum_coordIndicator_binaryEquiv hκ0 hκ1,
      sum_randomSubcubeSlice_eq_affine]
  have hcube (sigma : Equiv.Perm (Fin n)) :
      (∑ r : Fin k,
        distToSet (cubeCoeff sigma r) ({0, -1, 1} : Finset ℝ) ^ 2) ≤
        K * cubeError sigma := by
    apply hclassical k (cubeFun sigma) (cubeConst sigma) (cubeCoeff sigma) (cubeError sigma)
    · intro x
      exact hf (cubePoint sigma x)
    · rfl
  have havg := Probability.avg_le_avg hcube
  have hleft :
      Probability.avg (fun sigma : Equiv.Perm (Fin n) =>
        ∑ r : Fin k,
          distToSet (cubeCoeff sigma r) ({0, -1, 1} : Finset ℝ) ^ 2) =
        (k : ℝ) * avgDistinctPairs (fun p =>
          distToSet (coeff p.1 - coeff p.2) ({0, -1, 1} : Finset ℝ) ^ 2) := by
    rw [avgDistinctPairs_eq_avg_distinctPair (by omega : 1 < n)]
    have hmatch := avg_sum_randomMatchedPair hkk
      (fun p : DistinctPair n =>
        distToSet (coeff p.val.1 - coeff p.val.2) ({0, -1, 1} : Finset ℝ) ^ 2)
    simpa only [cubeCoeff, randomMatchedPair] using hmatch
  have hcubeError (sigma : Equiv.Perm (Fin n)) :
      cubeError sigma = Boolean.Cube.avg (fun x => (f (cubePoint sigma x) -
        ∑ j : Fin n, coeff j * coordIndicator j 1 (cubePoint sigma x)) ^ 2) := by
    unfold cubeError cubeFun
    apply congrArg Boolean.Cube.avg
    funext x
    rw [hrestrictedAffine]
  have cubeAvg_eq_ustAvg (q : (Fin k → Bool) → ℝ) : Boolean.Cube.avg q = Probability.avg q := by
    unfold Boolean.Cube.avg Probability.avg
    ring
  have herrorAvg : Probability.avg cubeError =
      Probability.avg (fun u : Multislice n 2 κ =>
        (f u - ∑ j : Fin n, coeff j * coordIndicator j 1 u) ^ 2) := by
    calc
      Probability.avg cubeError = Probability.avg (fun sigma : Equiv.Perm (Fin n) =>
          Probability.avg (fun x : Fin k → Bool => (f (cubePoint sigma x) -
            ∑ j : Fin n, coeff j * coordIndicator j 1 (cubePoint sigma x)) ^ 2)) := by
        apply congrArg Probability.avg
        funext sigma
        rw [hcubeError, cubeAvg_eq_ustAvg]
      _ = Probability.avg (fun S : Slice n k =>
          (f (e.symm S) -
            ∑ j : Fin n, coeff j * coordIndicator j 1 (e.symm S)) ^ 2) := by
        simpa only [cubePoint] using
          (avg_avg_randomSubcubeSlice hkk (fun S : Slice n k =>
            (f (e.symm S) -
              ∑ j : Fin n, coeff j * coordIndicator j 1 (e.symm S)) ^ 2))
      _ = Probability.avg (fun u : Multislice n 2 κ =>
          (f u - ∑ j : Fin n, coeff j * coordIndicator j 1 u) ^ 2) := by
        simpa only using (Probability.avg_equiv e.symm (fun u : Multislice n 2 κ =>
          (f u - ∑ j : Fin n, coeff j * coordIndicator j 1 u) ^ 2))
  rw [hleft, Probability.avg_mul_left, herrorAvg] at havg
  exact havg.trans (mul_le_mul_of_nonneg_left happrox hK.le)

/-- **Filmus Corollary 4.5.** Correcting the affine coefficients by a vector with small complete
pairwise variance changes the approximation only by the original error and that variance. -/
theorem filmus_affine_correction {n k : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (f : Slice n k → ℝ) (c d : Fin n → ℝ) (ε A : ℝ)
    (happrox : Probability.avg (fun S => (f S -
      ∑ i : Fin n, c i * Slice.coordIndicator i S) ^ 2) ≤ ε)
    (hpair : (k : ℝ) * avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) ≤ A) :
    ∃ m : ℝ, Probability.avg (fun S => (f S -
      ((∑ i : Fin n, (c i - d i) * Slice.coordIndicator i S) + m)) ^ 2) ≤
        2 * ε + 2 * A := by
  classical
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos (by omega))
  let ell : Slice n k → ℝ := fun S =>
    ∑ i : Fin n, c i * Slice.coordIndicator i S
  let r : Slice n k → ℝ := fun S =>
    ∑ i : Fin n, d i * Slice.coordIndicator i S
  let g : Slice n k → ℝ := fun S =>
    ∑ i : Fin n, (c i - d i) * Slice.coordIndicator i S
  let m := Slice.mean r
  refine ⟨m, ?_⟩
  have hsplit (S : Slice n k) :
      f S - (g S + m) = (f S - ell S) + (r S - m) := by
    have hell : ell S = g S + r S := by
      dsimp [ell, g, r]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hell]
    ring
  have hpoint (S : Slice n k) :
      (f S - (g S + m)) ^ 2 ≤
        2 * (f S - ell S) ^ 2 + 2 * (r S - m) ^ 2 := by
    rw [hsplit]
    nlinarith [sq_nonneg ((f S - ell S) - (r S - m))]
  have havg := Probability.avg_le_avg hpoint
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at havg
  have hr : Probability.avg (fun S => (r S - m) ^ 2) ≤ A := by
    have hvar := filmus_slice_variance_le_avgDistinctPairs hk hkn d
    have hcenter :
        Probability.avg (fun S => (r S - m) ^ 2) = variance r := by
      rw [slice_variance_eq_centered_norm]
      unfold l2NormSq l2Inner
      dsimp [m]
      apply congrArg Probability.avg
      funext S
      ring
    rw [hcenter]
    exact hvar.trans hpair
  change Probability.avg (fun S => (f S - (g S + m)) ^ 2) ≤ 2 * ε + 2 * A
  exact havg.trans (add_le_add
    (mul_le_mul_of_nonneg_left (by simpa only [ell] using happrox) (by norm_num))
    (mul_le_mul_of_nonneg_left hr (by norm_num)))

set_option maxHeartbeats 400000 in
/-- **Filmus Lemma 4.12.** The affine approximant can be replaced by a difference of two
coordinate sums. Their normalized sizes have small product, and the replacement preserves the
`O(epsilon)` approximation error. -/
theorem filmus_large_error_signed_difference :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k →
        2 ≤ k → 2 * k ≤ n →
        ∀ (f : Multislice n 2 κ → ℝ) (coeff : Fin n → ℝ) (ε : ℝ), IsBooleanFun f →
          Probability.avg (fun u => (f u -
            ∑ i : Fin n, coeff i * coordIndicator i 1 u) ^ 2) ≤ ε →
          ∃ (Splus Sminus : Finset (Fin n)) (m : ℝ),
            Disjoint Splus Sminus ∧
            (Splus.card : ℝ) / (n : ℝ) * ((Sminus.card : ℝ) / (n : ℝ)) ≤
              K * ε / (k : ℝ) ∧
            Probability.avg (fun u => (f u -
              (((∑ i ∈ Splus, coordIndicator i 1 u) -
                ∑ i ∈ Sminus, coordIndicator i 1 u) + m)) ^ 2) ≤ K * ε := by
  classical
  obtain ⟨K₀, hK₀, hsubcube⟩ := filmus_random_subcube_pairwise_bound
  let K : ℝ := 2 + 1312 * K₀
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox
  have hn : 2 ≤ n := by omega
  have hkR : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let e := binaryMultisliceEquivSlice hκ0 hκ1
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos (by omega))
  let : Nonempty (Multislice n 2 κ) := ⟨e.symm (Classical.choice inferInstance)⟩
  have hε : 0 ≤ ε :=
    (Probability.avg_nonneg (fun u => sq_nonneg (f u -
      ∑ i : Fin n, coeff i * coordIndicator i 1 u))).trans happrox
  let q : Fin n × Fin n → ℝ := fun p =>
    distToSet (coeff p.1 - coeff p.2) ({0, -1, 1} : Finset ℝ) ^ 2
  have hpairOriginal : (k : ℝ) * avgDistinctPairs q ≤ K₀ * ε := by
    simpa only [q] using hsubcube n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox
  obtain ⟨Splus, Sminus, d, hdisjoint, hproduct, hpairD, hcorrection⟩ :=
    filmus_signed_coefficient_partition hn coeff
  have hpairCorrected :
      (k : ℝ) * avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) ≤
        656 * (K₀ * ε) := by
    calc
      (k : ℝ) * avgDistinctPairs (fun p => (d p.1 - d p.2) ^ 2) ≤
          (k : ℝ) * (656 * avgDistinctPairs q) :=
        mul_le_mul_of_nonneg_left hpairD hkR.le
      _ = 656 * ((k : ℝ) * avgDistinctPairs q) := by ring
      _ ≤ 656 * (K₀ * ε) := mul_le_mul_of_nonneg_left hpairOriginal (by norm_num)
  let fslice : Slice n k → ℝ := fun T => f (e.symm T)
  have hsliceSum (a : Fin n → ℝ) (T : Slice n k) :
      (∑ i : Fin n, a i * Slice.coordIndicator i T) = ∑ i ∈ T.val, a i := by
    simp [Slice.coordIndicator]
  have happroxSlice : Probability.avg (fun T : Slice n k => (fslice T -
      ∑ i : Fin n, coeff i * Slice.coordIndicator i T) ^ 2) ≤ ε := by
    calc
      Probability.avg (fun T : Slice n k => (fslice T -
          ∑ i : Fin n, coeff i * Slice.coordIndicator i T) ^ 2) =
          Probability.avg (fun T : Slice n k => (f (e.symm T) -
            ∑ i : Fin n, coeff i * coordIndicator i 1 (e.symm T)) ^ 2) := by
        apply congrArg Probability.avg
        funext T
        dsimp [fslice]
        rw [sum_coordIndicator_binaryEquiv hκ0 hκ1, hsliceSum]
      _ = Probability.avg (fun u : Multislice n 2 κ => (f u -
          ∑ i : Fin n, coeff i * coordIndicator i 1 u) ^ 2) := by
        simpa only using Probability.avg_equiv e.symm (fun u : Multislice n 2 κ => (f u -
          ∑ i : Fin n, coeff i * coordIndicator i 1 u) ^ 2)
      _ ≤ ε := happrox
  obtain ⟨m, hcorrected⟩ := filmus_affine_correction hk hkn fslice coeff d
    ε (656 * (K₀ * ε)) happroxSlice hpairCorrected
  have hcoeffCorrection (T : Slice n k) :
      (∑ i : Fin n, (coeff i - d i) * Slice.coordIndicator i T) =
        (∑ i ∈ Splus, Slice.coordIndicator i T) -
          ∑ i ∈ Sminus, Slice.coordIndicator i T := by
    calc
      (∑ i : Fin n, (coeff i - d i) * Slice.coordIndicator i T) =
          ∑ i : Fin n,
            ((if i ∈ Splus then Slice.coordIndicator i T else 0) -
              if i ∈ Sminus then Slice.coordIndicator i T else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hcorrection]
        by_cases hiPlus : i ∈ Splus
        · have hiMinus : i ∉ Sminus := by
            intro hiMinus
            exact (Finset.disjoint_left.mp hdisjoint) hiPlus hiMinus
          simp [hiPlus, hiMinus]
        · by_cases hiMinus : i ∈ Sminus <;> simp [hiPlus, hiMinus]
      _ = (∑ i ∈ Splus, Slice.coordIndicator i T) -
          ∑ i ∈ Sminus, Slice.coordIndicator i T := by
        rw [Finset.sum_sub_distrib]
        simp
  have hcorrected' : Probability.avg (fun T : Slice n k => (fslice T -
      (((∑ i ∈ Splus, Slice.coordIndicator i T) -
        ∑ i ∈ Sminus, Slice.coordIndicator i T) + m)) ^ 2) ≤ K * ε := by
    calc
      _ = Probability.avg (fun T : Slice n k => (fslice T -
          ((∑ i : Fin n, (coeff i - d i) * Slice.coordIndicator i T) + m)) ^ 2) := by
        apply congrArg Probability.avg
        funext T
        rw [hcoeffCorrection]
      _ ≤ 2 * ε + 2 * (656 * (K₀ * ε)) := hcorrected
      _ = K * ε := by dsimp [K]; ring
  have hproduct' :
      (Splus.card : ℝ) / (n : ℝ) * ((Sminus.card : ℝ) / (n : ℝ)) ≤
        K * ε / (k : ℝ) := by
    have havgQ : avgDistinctPairs q ≤ K₀ * ε / (k : ℝ) := by
      apply (le_div_iff₀ hkR).2
      simpa [mul_comm] using hpairOriginal
    calc
      (Splus.card : ℝ) / (n : ℝ) * ((Sminus.card : ℝ) / (n : ℝ)) ≤
          4 * avgDistinctPairs q := hproduct
      _ ≤ 4 * (K₀ * ε / (k : ℝ)) := mul_le_mul_of_nonneg_left havgQ (by norm_num)
      _ = (4 * K₀) * ε / (k : ℝ) := by ring
      _ ≤ K * ε / (k : ℝ) := by
        apply div_le_div_of_nonneg_right
        · exact mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith) hε
        · exact hkR.le
  refine ⟨Splus, Sminus, m, hdisjoint, hproduct', ?_⟩
  calc
    Probability.avg (fun u : Multislice n 2 κ => (f u -
        (((∑ i ∈ Splus, coordIndicator i 1 u) -
          ∑ i ∈ Sminus, coordIndicator i 1 u) + m)) ^ 2) =
        Probability.avg (fun T : Slice n k => (fslice T -
          (((∑ i ∈ Splus, Slice.coordIndicator i T) -
            ∑ i ∈ Sminus, Slice.coordIndicator i T) + m)) ^ 2) := by
      rw [← Probability.avg_equiv e.symm]
      apply congrArg Probability.avg
      funext T
      dsimp [fslice]
      have hrestricted (i : Fin n) :
          coordIndicator i 1 (e.symm T) = Slice.coordIndicator i T := by
        unfold e
        simp [binaryMultisliceEquivSlice, coordIndicator, Slice.coordIndicator]
      simp_rw [hrestricted]
    _ ≤ K * ε := hcorrected'

/-- **Filmus Lemma 4.6.** In the small-error regime, shifting the smaller coefficient cluster by
one produces a signed coordinate sum whose remaining affine part has small variance. -/
theorem filmus_small_error_signed_sum :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k →
        2 ≤ k → 2 * k ≤ n →
        ∀ (f : Multislice n 2 κ → ℝ) (coeff : Fin n → ℝ) (ε : ℝ), IsBooleanFun f →
          Probability.avg (fun u => (f u -
            ∑ i : Fin n, coeff i * coordIndicator i 1 u) ^ 2) ≤ ε →
          ε < ((k : ℝ) / (n : ℝ)) / 128 →
          ∃ (S : Finset (Fin n)) (sgn m : ℝ),
            (sgn = 1 ∨ sgn = -1) ∧ S.card ≤ n / 2 ∧
            Probability.avg (fun u => (f u -
              (sgn * ∑ i ∈ S, coordIndicator i 1 u) - m) ^ 2) ≤ K * ε := by
  classical
  obtain ⟨K₀, hK₀, hsubcube⟩ := filmus_random_subcube_pairwise_bound
  refine ⟨2 + 2 * K₀, by positivity, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox hsmallError
  have hn : 0 < n := by omega
  have hp : 0 < (k : ℝ) / (n : ℝ) := by positivity
  obtain ⟨c, d, S, hcd, hScard, hclusterS, hclusterOutside⟩ :=
    filmus_coefficient_two_clusters hκ0 hκ1 hk hkn f coeff ε hf happrox
  let sgn : ℝ := d - c
  have hsgnAbs : |sgn| = 1 := by
    dsimp [sgn]
    rw [abs_sub_comm]
    exact hcd
  have hsgn : sgn = 1 ∨ sgn = -1 := by
    apply (sq_eq_one_iff).mp
    nlinarith [sq_abs sgn]
  let shifted : Fin n → ℝ := fun i => coeff i - if i ∈ S then sgn else 0
  have hclusterBound : 8 * ε / ((k : ℝ) / (n : ℝ)) < 1 / 16 := by
    apply (div_lt_iff₀ hp).2
    nlinarith
  have hshiftedNearSq (i : Fin n) : (shifted i - c) ^ 2 < 1 / 16 := by
    by_cases hi : i ∈ S
    · have hiBound := hclusterS i hi
      have hident : shifted i - c = coeff i - d := by
        dsimp [shifted, sgn]
        rw [ite_eq_left hi]
        ring
      rw [hident]
      exact hiBound.trans_lt hclusterBound
    · have hiBound := hclusterOutside i hi
      have hident : shifted i - c = coeff i - c := by simp [shifted, hi]
      rw [hident]
      exact hiBound.trans_lt hclusterBound
  have hshiftedNear (i : Fin n) : |shifted i - c| < 1 / 4 := by
    have hsquare : |shifted i - c| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
      rw [sq_abs]
      norm_num
      exact hshiftedNearSq i
    nlinarith [abs_nonneg (shifted i - c)]
  have hshiftedDiff (i j : Fin n) : |shifted i - shifted j| < 1 / 2 := by
    calc
      |shifted i - shifted j| = |(shifted i - c) - (shifted j - c)| := by ring_nf
      _ ≤ |shifted i - c| + |shifted j - c| := abs_sub _ _
      _ < 1 / 2 := by linarith [hshiftedNear i, hshiftedNear j]
  have hdistance (i j : Fin n) :
      distToSet (coeff i - coeff j) ({0, -1, 1} : Finset ℝ) ^ 2 =
        (shifted i - shifted j) ^ 2 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · have h := distToSet_zero_pm_one_sq_eq_shifted_sq
        (coeff i - coeff j) 0 (Or.inl rfl)
        (by simpa [shifted, hi, hj] using hshiftedDiff i j)
      simpa [shifted, hi, hj] using h
    · rcases hsgn with hsgn | hsgn
      · have h := distToSet_zero_pm_one_sq_eq_shifted_sq
          (coeff i - coeff j) (-1) (Or.inr (Or.inr rfl))
          (by
            convert hshiftedDiff i j using 1; simp [shifted, hi, hj, hsgn]; ring_nf)
        convert h using 1; simp [shifted, hi, hj, hsgn]; ring
      · have h := distToSet_zero_pm_one_sq_eq_shifted_sq
          (coeff i - coeff j) 1 (Or.inr (Or.inl rfl))
          (by
            convert hshiftedDiff i j using 1; simp [shifted, hi, hj, hsgn]; ring_nf)
        convert h using 1; simp [shifted, hi, hj, hsgn]; ring
    · rcases hsgn with hsgn | hsgn
      · have h := distToSet_zero_pm_one_sq_eq_shifted_sq
          (coeff i - coeff j) 1 (Or.inr (Or.inl rfl))
          (by
            convert hshiftedDiff i j using 1; simp [shifted, hi, hj, hsgn]; ring_nf)
        convert h using 1; simp [shifted, hi, hj, hsgn]; ring
      · have h := distToSet_zero_pm_one_sq_eq_shifted_sq
          (coeff i - coeff j) (-1) (Or.inr (Or.inr rfl))
          (by
            convert hshiftedDiff i j using 1; simp [shifted, hi, hj, hsgn]; ring_nf)
        convert h using 1; simp [shifted, hi, hj, hsgn]; ring
    · have h := distToSet_zero_pm_one_sq_eq_shifted_sq
        (coeff i - coeff j) 0 (Or.inl rfl)
        (by simpa [shifted, hi, hj] using hshiftedDiff i j)
      simpa [shifted, hi, hj] using h
  have hpairOriginal := hsubcube n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox
  have hpairShifted :
      (k : ℝ) * avgDistinctPairs (fun p => (shifted p.1 - shifted p.2) ^ 2) ≤ K₀ * ε := by
    calc
      (k : ℝ) * avgDistinctPairs (fun p => (shifted p.1 - shifted p.2) ^ 2) =
          (k : ℝ) * avgDistinctPairs (fun p =>
            distToSet (coeff p.1 - coeff p.2) ({0, -1, 1} : Finset ℝ) ^ 2) := by
        congr 2
        funext p
        exact (hdistance p.1 p.2).symm
      _ ≤ K₀ * ε := hpairOriginal
  let e := binaryMultisliceEquivSlice hκ0 hκ1
  let fslice : Slice n k → ℝ := fun T => f (e.symm T)
  have hsliceSum (a : Fin n → ℝ) (T : Slice n k) :
      (∑ i : Fin n, a i * Slice.coordIndicator i T) = ∑ i ∈ T.val, a i := by
    simp [Slice.coordIndicator]
  have happroxSlice : Probability.avg (fun T : Slice n k => (fslice T -
      ∑ i : Fin n, coeff i * Slice.coordIndicator i T) ^ 2) ≤ ε := by
    calc
      Probability.avg (fun T : Slice n k => (fslice T -
          ∑ i : Fin n, coeff i * Slice.coordIndicator i T) ^ 2) =
          Probability.avg (fun T : Slice n k => (f (e.symm T) -
            ∑ i : Fin n, coeff i * coordIndicator i 1 (e.symm T)) ^ 2) := by
        apply congrArg Probability.avg
        funext T
        dsimp [fslice]
        rw [sum_coordIndicator_binaryEquiv hκ0 hκ1, hsliceSum]
      _ = Probability.avg (fun u : Multislice n 2 κ => (f u -
          ∑ i : Fin n, coeff i * coordIndicator i 1 u) ^ 2) := by
        simpa only using Probability.avg_equiv e.symm (fun u : Multislice n 2 κ => (f u -
          ∑ i : Fin n, coeff i * coordIndicator i 1 u) ^ 2)
      _ ≤ ε := happrox
  obtain ⟨m, hcorrected⟩ := filmus_affine_correction hk hkn fslice coeff shifted
    ε (K₀ * ε) happroxSlice hpairShifted
  have hcoeffCorrection (T : Slice n k) :
      (∑ i : Fin n, (coeff i - shifted i) * Slice.coordIndicator i T) =
        sgn * ∑ i ∈ S, Slice.coordIndicator i T := by
    calc
      (∑ i : Fin n, (coeff i - shifted i) * Slice.coordIndicator i T) =
          ∑ i : Fin n, if i ∈ S then sgn * Slice.coordIndicator i T else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S <;> simp [shifted, hi]
      _ = ∑ i ∈ S, sgn * Slice.coordIndicator i T := by
        rw [← Finset.sum_filter]
        simp
      _ = sgn * ∑ i ∈ S, Slice.coordIndicator i T := by
        rw [Finset.mul_sum]
  have hcorrected' : Probability.avg (fun T : Slice n k => (fslice T -
      (sgn * ∑ i ∈ S, Slice.coordIndicator i T) - m) ^ 2) ≤
        (2 + 2 * K₀) * ε := by
    calc
      Probability.avg (fun T : Slice n k => (fslice T -
          (sgn * ∑ i ∈ S, Slice.coordIndicator i T) - m) ^ 2) =
          Probability.avg (fun T : Slice n k => (fslice T -
            ((∑ i : Fin n, (coeff i - shifted i) * Slice.coordIndicator i T) + m)) ^ 2) := by
        apply congrArg Probability.avg
        funext T
        rw [hcoeffCorrection]
        ring
      _ ≤ 2 * ε + 2 * (K₀ * ε) := hcorrected
      _ = (2 + 2 * K₀) * ε := by ring
  refine ⟨S, sgn, m, hsgn, hScard, ?_⟩
  calc
    Probability.avg (fun u : Multislice n 2 κ => (f u -
        (sgn * ∑ i ∈ S, coordIndicator i 1 u) - m) ^ 2) =
        Probability.avg (fun T : Slice n k => (fslice T -
          (sgn * ∑ i ∈ S, Slice.coordIndicator i T) - m) ^ 2) := by
      rw [← Probability.avg_equiv e.symm]
      apply congrArg Probability.avg
      funext T
      dsimp [fslice]
      have hrestricted (i : Fin n) :
          coordIndicator i 1 (e.symm T) = Slice.coordIndicator i T := by
        unfold e
        simp [binaryMultisliceEquivSlice, coordIndicator, Slice.coordIndicator]
      simp_rw [hrestricted]
    _ ≤ (2 + 2 * K₀) * ε := hcorrected'

/-- **Filmus Lemma 4.11.** In the regime `epsilon < (k/n)/128`, the signed coordinate-sum
approximation rounds to an OR (after possibly complementing the Boolean function), with support
of size `O(sqrt epsilon / (k/n))`. -/
theorem filmus_small_error_or_approximation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k →
        2 ≤ k → 2 * k ≤ n →
        ∀ (f : Multislice n 2 κ → ℝ) (coeff : Fin n → ℝ) (ε : ℝ), IsBooleanFun f →
          Probability.avg (fun u => (f u -
            ∑ i : Fin n, coeff i * coordIndicator i 1 u) ^ 2) ≤ ε →
          ε < ((k : ℝ) / (n : ℝ)) / 128 →
          ∃ (S : Finset (Fin n)) (flip : Bool),
            (S.card : ℝ) ≤ max 1 (K * Real.sqrt ε / ((k : ℝ) / (n : ℝ))) ∧
            Probability.avg (fun u =>
              ((if flip then 1 - f u else f u) - orIndicator S u) ^ 2) ≤ K * ε := by
  classical
  obtain ⟨K₀, hK₀, hsigned⟩ := filmus_small_error_signed_sum
  let K : ℝ := 1 + 296516 * K₀
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox hsmall
  have hkn' : k ≤ n := by omega
  have hkHalf : k ≤ n / 2 := by omega
  have hnPos : 0 < n := by omega
  have hp : 0 < (k : ℝ) / (n : ℝ) := by positivity
  let e := binaryMultisliceEquivSlice hκ0 hκ1
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn')
  let : Nonempty (Multislice n 2 κ) := ⟨e.symm (Classical.choice inferInstance)⟩
  have hε : 0 ≤ ε :=
    (Probability.avg_nonneg (fun u => sq_nonneg (f u -
      ∑ i : Fin n, coeff i * coordIndicator i 1 u))).trans happrox
  by_cases hrounding : K₀ * ε ≤ 1 / 200000
  · obtain ⟨S, sgn, m, hsgn, hScard, hsignedApprox⟩ :=
      hsigned n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox hsmall
    let fslice : Slice n k → ℝ := fun T => f (e.symm T)
    have hfslice (T : Slice n k) : fslice T = 0 ∨ fslice T = 1 := hf (e.symm T)
    have hsum (T : Slice n k) :
        (∑ i ∈ S, coordIndicator i 1 (e.symm T)) = ((T.val ∩ S).card : ℝ) := by
      calc
        (∑ i ∈ S, coordIndicator i 1 (e.symm T)) =
            ∑ i ∈ S, Slice.coordIndicator i T := by
          apply Finset.sum_congr rfl
          intro i _
          unfold e
          simp [binaryMultisliceEquivSlice, coordIndicator, Slice.coordIndicator]
        _ = ((T.val ∩ S).card : ℝ) := by
          rw [Finset.inter_comm]
          simp [Slice.coordIndicator]
    have hscaleRoot : Real.sqrt (96512 * K₀) ≤ K := by
      have hsqrtA : Real.sqrt (96512 * K₀) ≤ 1 + 96512 * K₀ := by
        apply (Real.sqrt_le_iff).2
        constructor
        · positivity
        · nlinarith [sq_nonneg (96512 * K₀)]
      apply hsqrtA.trans
      dsimp [K]
      nlinarith
    have hsizeScale :
        Real.sqrt (96512 * (K₀ * ε)) / ((k : ℝ) / (n : ℝ)) ≤
          K * Real.sqrt ε / ((k : ℝ) / (n : ℝ)) := by
      apply div_le_div_of_nonneg_right _ hp.le
      rw [show 96512 * (K₀ * ε) = (96512 * K₀) * ε by ring,
        Real.sqrt_mul (by positivity : 0 ≤ 96512 * K₀)]
      exact mul_le_mul_of_nonneg_right hscaleRoot (Real.sqrt_nonneg ε)
    rcases hsgn with hsgn | hsgn
    · subst sgn
      have hpositiveApprox :
          Probability.avg (fun T : Slice n k =>
            (fslice T - ((T.val ∩ S).card : ℝ) - m) ^ 2) ≤ K₀ * ε := by
        calc
          _ = Probability.avg (fun T : Slice n k =>
              (f (e.symm T) -
                (1 * ∑ i ∈ S, coordIndicator i 1 (e.symm T)) - m) ^ 2) := by
            apply congrArg Probability.avg
            funext T
            rw [hsum]
            dsimp [fslice]
            ring
          _ = Probability.avg (fun u : Multislice n 2 κ =>
              (f u - (1 * ∑ i ∈ S, coordIndicator i 1 u) - m) ^ 2) := by
            simpa only using Probability.avg_equiv e.symm (fun u : Multislice n 2 κ =>
              (f u - (1 * ∑ i ∈ S, coordIndicator i 1 u) - m) ^ 2)
          _ ≤ K₀ * ε := hsignedApprox
      obtain ⟨S', flip, hSsub, hS'card, herror⟩ :=
        filmus_small_error_round_to_or S hk hkHalf hScard fslice hfslice m (K₀ * ε)
          hrounding hpositiveApprox
      refine ⟨S', flip, ?_, ?_⟩
      · exact hS'card.trans (max_le_max le_rfl hsizeScale)
      · calc
          Probability.avg (fun u : Multislice n 2 κ =>
              ((if flip then 1 - f u else f u) - orIndicator S' u) ^ 2) =
              Probability.avg (fun T : Slice n k =>
                ((if flip then 1 - fslice T else fslice T) - sliceOrIndicator S' T) ^ 2) := by
            rw [← Probability.avg_equiv e.symm]
            apply congrArg Probability.avg
            funext T
            rw [orIndicator_binaryEquiv hκ0 hκ1]
          _ ≤ 4 * (K₀ * ε) := herror
          _ ≤ K * ε := by
            rw [show 4 * (K₀ * ε) = (4 * K₀) * ε by ring]
            exact mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith) hε
    · subst sgn
      let fneg : Slice n k → ℝ := fun T => 1 - f (e.symm T)
      have hfneg (T : Slice n k) : fneg T = 0 ∨ fneg T = 1 := by
        rcases hf (e.symm T) with hzero | hone
        · right
          simp [fneg, hzero]
        · left
          simp [fneg, hone]
      have hnegativeApprox :
          Probability.avg (fun T : Slice n k =>
            (fneg T - ((T.val ∩ S).card : ℝ) - (1 - m)) ^ 2) ≤ K₀ * ε := by
        calc
          _ = Probability.avg (fun T : Slice n k =>
              (f (e.symm T) -
                ((-1) * ∑ i ∈ S, coordIndicator i 1 (e.symm T)) - m) ^ 2) := by
            apply congrArg Probability.avg
            funext T
            rw [hsum]
            dsimp [fneg]
            ring
          _ = Probability.avg (fun u : Multislice n 2 κ =>
              (f u - ((-1) * ∑ i ∈ S, coordIndicator i 1 u) - m) ^ 2) := by
            simpa only using Probability.avg_equiv e.symm (fun u : Multislice n 2 κ =>
              (f u - ((-1) * ∑ i ∈ S, coordIndicator i 1 u) - m) ^ 2)
          _ ≤ K₀ * ε := hsignedApprox
      obtain ⟨S', flip, hSsub, hS'card, herror⟩ :=
        filmus_small_error_round_to_or S hk hkHalf hScard fneg hfneg (1 - m) (K₀ * ε)
          hrounding hnegativeApprox
      cases flip
      · refine ⟨S', true, hS'card.trans (max_le_max le_rfl hsizeScale), ?_⟩
        calc
          Probability.avg (fun u : Multislice n 2 κ =>
              ((1 - f u) - orIndicator S' u) ^ 2) =
              Probability.avg (fun T : Slice n k =>
                (fneg T - sliceOrIndicator S' T) ^ 2) := by
            rw [← Probability.avg_equiv e.symm]
            apply congrArg Probability.avg
            funext T
            rw [orIndicator_binaryEquiv hκ0 hκ1]
          _ ≤ 4 * (K₀ * ε) := by simpa using herror
          _ ≤ K * ε := by
            rw [show 4 * (K₀ * ε) = (4 * K₀) * ε by ring]
            exact mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith) hε
      · refine ⟨S', false, hS'card.trans (max_le_max le_rfl hsizeScale), ?_⟩
        calc
          Probability.avg (fun u : Multislice n 2 κ =>
              (f u - orIndicator S' u) ^ 2) =
              Probability.avg (fun T : Slice n k =>
                ((1 - fneg T) - sliceOrIndicator S' T) ^ 2) := by
            rw [← Probability.avg_equiv e.symm]
            apply congrArg Probability.avg
            funext T
            rw [orIndicator_binaryEquiv hκ0 hκ1]
            dsimp [fneg]
            ring
          _ ≤ 4 * (K₀ * ε) := by simpa using herror
          _ ≤ K * ε := by
            rw [show 4 * (K₀ * ε) = (4 * K₀) * ε by ring]
            exact mul_le_mul_of_nonneg_right (by dsimp [K]; nlinarith) hε
  · refine ⟨∅, false, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact le_trans (by norm_num) (le_max_left _ _)
    · have hpoint (u : Multislice n 2 κ) :
          (f u - orIndicator (∅ : Finset (Fin n)) u) ^ 2 ≤ 1 := by
        rcases hf u with hzero | hone
        · simp [orIndicator, hzero]
        · simp [orIndicator, hone]
      have havg := Probability.avg_le_avg hpoint
      rw [Probability.avg_const] at havg
      have hcoefficient : 200000 * K₀ ≤ K := by
        dsimp [K]
        nlinarith
      have hlarge : 1 ≤ K * ε := by
        have hscaled := mul_le_mul_of_nonneg_right hcoefficient hε
        nlinarith
      exact havg.trans hlarge

/-- On a nontrivial binary slice, every affine degree-one function has Filmus's coefficient form
`ell(u) = ∑ j, coeff j * x_{j,1}` with no separate constant. The fixed-weight identity absorbs the
constant uniformly into the coefficients. -/
theorem binary_degreeOne_coefficients {n k : ℕ} {κ : Fin 2 → ℕ}
    (ell : Multislice n 2 κ → ℝ) (hell : IsDegreeOne ell)
    (hκ1 : κ 1 = k) (hk : 0 < k) :
    ∃ coeff : Fin n → ℝ,
      ell = fun u => ∑ j : Fin n, coeff j * coordIndicator j 1 u := by
  classical
  obtain ⟨c0, a, hrepr⟩ := hell
  let base : ℝ := c0 + ∑ j : Fin n, a j 0
  let coeff : Fin n → ℝ := fun j => a j 1 - a j 0 + base / (k : ℝ)
  refine ⟨coeff, ?_⟩
  rw [hrepr]
  funext u
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hcolour (j : Fin n) : coordIndicator j 0 u + coordIndicator j 1 u = 1 := by
    simpa only [Fin.sum_univ_two] using sum_coordIndicator_colour (u := u) j
  have hweight : ∑ j : Fin n, coordIndicator j 1 u = (k : ℝ) := by
    rw [sum_coordIndicator_coord, hκ1]
  have hinner :
      (∑ j : Fin n, ∑ i : Fin 2, a j i * coordIndicator j i u) =
        ∑ j : Fin n, (a j 0 + (a j 1 - a j 0) * coordIndicator j 1 u) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [Fin.sum_univ_two]
    have hzero : coordIndicator j 0 u = 1 - coordIndicator j 1 u := by
      linarith [hcolour j]
    rw [hzero]
    ring
  rw [hinner, Finset.sum_add_distrib]
  change c0 + ((∑ j : Fin n, a j 0) +
      ∑ j : Fin n, (a j 1 - a j 0) * coordIndicator j 1 u) =
    ∑ j : Fin n, (a j 1 - a j 0 + base / (k : ℝ)) * coordIndicator j 1 u
  have hcoeffSum :
      (∑ j : Fin n, (a j 1 - a j 0 + base / (k : ℝ)) * coordIndicator j 1 u) =
        (∑ j : Fin n, (a j 1 - a j 0) * coordIndicator j 1 u) +
          base / (k : ℝ) * ∑ j : Fin n, coordIndicator j 1 u := by
    calc
      _ = ∑ j : Fin n, ((a j 1 - a j 0) * coordIndicator j 1 u +
          base / (k : ℝ) * coordIndicator j 1 u) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcoeffSum, hweight]
  dsimp [base]
  field_simp [hkR]
  ring

/-! ### Fixed-coordinate fibres for the colour induction

For the inductive step in §3.2 we keep the colour of one coordinate visible.  Removing that
coordinate lowers exactly one prescribed fibre, and `Fin.insertNthEquiv` gives the inverse
reconstruction.  The declarations below are bijections and counting identities for these
fibres. -/

/-- The prescribed weights after fixing one coordinate to colour `I`. -/
def inductionReducedWeights {c : ℕ} (κ : Fin c → ℕ) (I : Fin c) : Fin c → ℕ :=
  fun x => κ x - if x = I then 1 else 0

lemma inductionReducedWeights_sum {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i : Fin c, κ i = m + 1)
    (hpos : ∀ i, 0 < κ i) (I : Fin c) :
    ∑ x : Fin c, inductionReducedWeights κ I x = m := by
  unfold inductionReducedWeights
  have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
      (if x = I then 1 else 0) ≤ κ x := by
    intro x hx
    by_cases hxi : x = I
    · simpa [hxi] using Nat.succ_le_of_lt (hpos I)
    · simp [hxi]
  rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
  have hi : (∑ x : Fin c, if x = I then 1 else 0) = 1 := by simp
  rw [hsum, hi]
  omega

/-- Transport along an arithmetic equality `n = n'`. The colour fibre counts are preserved by
the domain cast, so this is a multislice equivalence. -/
def multisliceCastEquiv {n n' c : ℕ} (h : n = n') {κ : Fin c → ℕ} :
    Multislice n c κ ≃ Multislice n' c κ where
  toFun u :=
    ⟨fun j => u.val ((Fin.castOrderIso h).symm j), by
      intro i
      let eSub : {j : Fin n' // u.val ((Fin.castOrderIso h).symm j) = i} ≃
          {j : Fin n // u.val j = i} :=
        Equiv.subtypeEquiv (Fin.castOrderIso h).symm (by intro j; rfl)
      have hc := Fintype.card_congr eSub
      have hc' : (Finset.univ.filter (fun j : Fin n' =>
          u.val ((Fin.castOrderIso h).symm j) = i)).card =
          (Finset.univ.filter (fun j : Fin n => u.val j = i)).card := by
        simpa [Fintype.card_subtype] using hc
      rw [hc']
      exact u.property i⟩
  invFun v :=
    ⟨fun j => v.val ((Fin.castOrderIso h) j), by
      intro i
      let eSub : {j : Fin n // v.val ((Fin.castOrderIso h) j) = i} ≃
          {j : Fin n' // v.val j = i} :=
        Equiv.subtypeEquiv (Fin.castOrderIso h) (by intro j; rfl)
      have hc := Fintype.card_congr eSub
      have hc' : (Finset.univ.filter (fun j : Fin n =>
          v.val ((Fin.castOrderIso h) j) = i)).card =
          (Finset.univ.filter (fun j : Fin n' => v.val j = i)).card := by
        simpa [Fintype.card_subtype] using hc
      rw [hc']
      exact v.property i⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    simp
  right_inv v := by
    apply Subtype.ext
    funext j
    simp

theorem avg_multisliceCastEquiv {n n' c : ℕ} (h : n = n') {κ : Fin c → ℕ}
    (F : Multislice n c κ → ℝ) :
    Probability.avg (fun u : Multislice n' c κ => F ((multisliceCastEquiv h).symm u)) =
      Probability.avg F := by
  exact Probability.avg_equiv (multisliceCastEquiv h).symm F

/-- The fibre-cardinality identity obtained by splitting `Fin (m+1)` at `p`. -/
lemma filter_succAbove_card_add {m c : ℕ} (u : Fin (m + 1) → Fin c) (p : Fin (m + 1))
    (x : Fin c) :
    (Finset.univ.filter (fun j : Fin m => u (p.succAbove j) = x)).card +
        (if u p = x then 1 else 0) =
      (Finset.univ.filter (fun j : Fin (m + 1) => u j = x)).card := by
  rw [Fin.univ_succAbove m p]
  simp only [Finset.filter_cons, Finset.filter_map]
  by_cases h : u p = x
  · simp [h, Function.comp]
  · simp [h, Function.comp]

/-- Restriction of a fixed-colour fibre to the remaining coordinates. -/
def fixedColorRestriction {m c : ℕ} {κ : Fin c → ℕ} (p : Fin (m + 1)) (I : Fin c) :
    {u : Multislice (m + 1) c κ // (u : Fin (m + 1) → Fin c) p = I} →
      Multislice m c (inductionReducedWeights κ I) :=
  fun u => ⟨fun j => (u : Fin (m + 1) → Fin c) (p.succAbove j), by
    intro x
    have hcard := filter_succAbove_card_add (u : Fin (m + 1) → Fin c) p x
    rw [u.val.property x] at hcard
    have hfix : (u : Fin (m + 1) → Fin c) p = I := u.property
    have hif : (if (u : Fin (m + 1) → Fin c) p = x then 1 else 0) =
        (if x = I then 1 else 0) := by
      by_cases hxi : x = I
      · simp [hfix, hxi]
      · have hne : I ≠ x := fun h => hxi h.symm
        simp [hfix, hxi, hne]
    rw [hif] at hcard
    dsimp [inductionReducedWeights]
    omega⟩

/-- Insertion of a fixed colour into a reduced multislice. -/
def fixedColorExtension {m c : ℕ} {κ : Fin c → ℕ} (p : Fin (m + 1)) (I : Fin c)
    (hI : 0 < κ I) (v : Multislice m c (inductionReducedWeights κ I)) :
    Multislice (m + 1) c κ :=
  ⟨(Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
      (I, (v : Fin m → Fin c)), by
    intro x
    have hcard := filter_succAbove_card_add
      ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
        (I, (v : Fin m → Fin c))) p x
    have hrest : (Finset.univ.filter (fun j : Fin m =>
        ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
          (I, (v : Fin m → Fin c))) (p.succAbove j) = x)).card =
        (Finset.univ.filter (fun j : Fin m => (v : Fin m → Fin c) j = x)).card := by
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro j hj
      rw [Fin.insertNthEquiv_apply]
      simp
    rw [hrest, v.property x] at hcard
    have hp : (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
        (I, (v : Fin m → Fin c)) p = I := by
      rw [Fin.insertNthEquiv_apply]
      simp
    rw [hp] at hcard
    dsimp [inductionReducedWeights] at hcard ⊢
    by_cases hxi : x = I
    · subst x
      simp only [ite_true, Nat.sub_add_cancel hI] at hcard ⊢
      exact hcard.symm
    · have hIx : I ≠ x := fun h => hxi h.symm
      simp only [ite_false, hxi, hIx] at hcard ⊢
      omega⟩

/-- Restricting an affine degree-one function to a fixed-colour fibre preserves the paper's
affine form, with the fixed coordinate contributing to the constant and all remaining coefficients
reindexed by `succAbove`. -/
theorem fixedColorRestriction_affine_formula {m c : ℕ} {κ : Fin c → ℕ}
    (p : Fin (m + 1)) (I : Fin c) (hI : 0 < κ I)
    (f : Multislice (m + 1) c κ → ℝ) (c0 : ℝ) (a : Fin (m + 1) → Fin c → ℝ)
    (hfa : f = fun u => c0 + ∑ j : Fin (m + 1),
      ∑ i : Fin c, a j i * coordIndicator j i u) :
    (fun v : Multislice m c (inductionReducedWeights κ I) =>
      f (fixedColorExtension p I hI v)) =
      fun v => c0 + a p I + ∑ q : Fin m, ∑ i : Fin c,
        a (p.succAbove q) i * coordIndicator q i v := by
  rw [hfa]
  funext v
  change c0 + ∑ j : Fin (m + 1), ∑ i : Fin c,
      a j i * coordIndicator j i (fixedColorExtension p I hI v) =
    c0 + a p I + ∑ q : Fin m, ∑ i : Fin c,
      a (p.succAbove q) i * coordIndicator q i v
  rw [Fin.sum_univ_succAbove
    (fun j : Fin (m + 1) => ∑ i : Fin c,
      a j i * coordIndicator j i (fixedColorExtension p I hI v)) p]
  have hp (i : Fin c) :
      coordIndicator p i (fixedColorExtension p I hI v) = if i = I then 1 else 0 := by
    change (if (fixedColorExtension p I hI v).val p = i then 1 else 0) = _
    simp [fixedColorExtension, eq_comm]
  have hq (q : Fin m) (i : Fin c) :
      coordIndicator (p.succAbove q) i (fixedColorExtension p I hI v) =
        coordIndicator q i v := by
    change (if (fixedColorExtension p I hI v).val (p.succAbove q) = i then 1 else 0) = _
    rw [show (fixedColorExtension p I hI v).val (p.succAbove q) = v.val q by
      change (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
        (I, (v : Fin m → Fin c)) (p.succAbove q) = v.val q
      rw [Fin.insertNthEquiv_apply]
      simp]
    simp [coordIndicator]
  have hfixed :
      (∑ i : Fin c, a p i * coordIndicator p i (fixedColorExtension p I hI v)) =
        a p I := by
    rw [Finset.sum_eq_single I]
    · rw [hp I]
      simp
    · intro i hi hne
      rw [hp i]
      simp [hne]
    · simp
  have htail :
      (∑ q : Fin m, ∑ i : Fin c,
        a (p.succAbove q) i *
          coordIndicator (p.succAbove q) i (fixedColorExtension p I hI v)) =
        ∑ q : Fin m, ∑ i : Fin c,
          a (p.succAbove q) i * coordIndicator q i v := by
    apply Finset.sum_congr rfl
    intro q hqmem
    apply Finset.sum_congr rfl
    intro i himem
    rw [hq q i]
  rw [hfixed, htail]
  ring

theorem fixedColorRestriction_isDegreeOne {m c : ℕ} {κ : Fin c → ℕ}
    (p : Fin (m + 1)) (I : Fin c) (hI : 0 < κ I)
    (f : Multislice (m + 1) c κ → ℝ) (hf : IsDegreeOne f) :
    IsDegreeOne (fun v : Multislice m c (inductionReducedWeights κ I) =>
      f (fixedColorExtension p I hI v)) := by
  obtain ⟨c0, a, hfa⟩ := hf
  refine ⟨c0 + a p I, (fun q i => a (p.succAbove q) i), ?_⟩
  exact fixedColorRestriction_affine_formula p I hI f c0 a hfa

/-- Exact equivalence between a fixed-colour fibre and the reduced multislice. -/
def fixedColorEquiv {m c : ℕ} {κ : Fin c → ℕ} (p : Fin (m + 1)) (I : Fin c)
    (hI : 0 < κ I) :
    {u : Multislice (m + 1) c κ // (u : Fin (m + 1) → Fin c) p = I} ≃
      Multislice m c (inductionReducedWeights κ I) :=
  { toFun := fixedColorRestriction p I
    invFun := fun v => ⟨fixedColorExtension p I hI v, by
      change (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
        (I, (v : Fin m → Fin c)) p = I
      rw [Fin.insertNthEquiv_apply]
      simp⟩
    left_inv := by
      intro u
      apply Subtype.ext
      apply Subtype.ext
      change (fixedColorExtension p I hI (fixedColorRestriction p I u) :
          Fin (m + 1) → Fin c) = (u : Fin (m + 1) → Fin c)
      apply (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p).symm.injective
      simp [fixedColorExtension, fixedColorRestriction, Fin.insertNthEquiv_symm_apply]
      constructor
      · exact u.property.symm
      · funext j
        rw [Fin.removeNth_apply]
    right_inv := by
      intro v
      apply Subtype.ext
      change (fun j => ((fixedColorExtension p I hI v : Multislice (m + 1) c κ) :
          Fin (m + 1) → Fin c) (p.succAbove j)) = (v : Fin m → Fin c)
      funext j
      change ((Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
        (I, (v : Fin m → Fin c))) (p.succAbove j) = (v : Fin m → Fin c) j
      rw [Fin.insertNthEquiv_apply]
      simp }

/-- A multislice on `m + 1` points is the disjoint union, over the colour `I` of coordinate `p`,
of the reduced multislices on the remaining `m` points. -/
def fixedColorSigmaEquiv {m c : ℕ} {κ : Fin c → ℕ} (p : Fin (m + 1))
    (hpos : ∀ I, 0 < κ I) :
    (Σ I : Fin c, Multislice m c (inductionReducedWeights κ I)) ≃
      Multislice (m + 1) c κ := by
  let colorAt : Multislice (m + 1) c κ → Fin c :=
    fun u => (u : Fin (m + 1) → Fin c) p
  let fibreEquiv : (Σ I : Fin c,
      {u : Multislice (m + 1) c κ // colorAt u = I}) ≃
      (Σ I : Fin c, Multislice m c (inductionReducedWeights κ I)) :=
    Equiv.sigmaCongrRight (fun I => fixedColorEquiv p I (hpos I))
  exact fibreEquiv.symm.trans (Equiv.sigmaFiberEquiv colorAt)

/-- Reindex a complete multislice sum by the retained colour and the reduced fibre. -/
theorem sum_fixedColor_reindex {m c : ℕ} {κ : Fin c → ℕ} (p : Fin (m + 1))
    (hpos : ∀ I, 0 < κ I) (f : Multislice (m + 1) c κ → ℝ) :
    (∑ u : Multislice (m + 1) c κ, f u) =
      ∑ I : Fin c, ∑ v : Multislice m c (inductionReducedWeights κ I),
        f (fixedColorExtension p I (hpos I) v) := by
  let e := fixedColorSigmaEquiv p hpos
  rw [← e.sum_comp]
  exact Fintype.sum_sigma' (fun I (v : Multislice m c (inductionReducedWeights κ I)) =>
    f (fixedColorExtension p I (hpos I) v))

/-- The conditional expectation disintegration associated with the fixed-colour reindex. -/
theorem avg_eq_sum_fixedColor_cardWeight {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 1) (hpos : ∀ x, 0 < κ x) (p : Fin (m + 1))
    (f : Multislice (m + 1) c κ → ℝ) :
    Probability.avg f =
      ∑ I : Fin c,
        ((Fintype.card (Multislice m c (inductionReducedWeights κ I)) : ℝ) /
          (Fintype.card (Multislice (m + 1) c κ) : ℝ)) *
          Probability.avg (fun v : Multislice m c (inductionReducedWeights κ I) =>
            f (fixedColorExtension p I (hpos I) v)) := by
  have hredsum : ∀ I : Fin c,
      ∑ x : Fin c, inductionReducedWeights κ I x = m := by
    intro I
    unfold inductionReducedWeights
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = I then 1 else 0) ≤ κ x := by
      intro x hx
      by_cases hxi : x = I
      · simpa [hxi] using Nat.succ_le_of_lt (hpos I)
      · simp [hxi]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi : (∑ x : Fin c, if x = I then 1 else 0) = 1 := by simp
    rw [hsum, hi]
    omega
  have hM : (Fintype.card (Multislice (m + 1) c κ) : ℝ) ≠ 0 := by
    have hp : 0 < Fintype.card (Multislice (m + 1) c κ) :=
      Fintype.card_pos_iff.mpr (Multislice.nonempty hsum)
    exact_mod_cast (Nat.ne_of_gt hp)
  have hR : ∀ I : Fin c,
      (Fintype.card (Multislice m c (inductionReducedWeights κ I)) : ℝ) ≠ 0 := by
    intro I
    have hp : 0 < Fintype.card (Multislice m c (inductionReducedWeights κ I)) :=
      Fintype.card_pos_iff.mpr (Multislice.nonempty (hredsum I))
    exact_mod_cast (Nat.ne_of_gt hp)
  calc
    Probability.avg f =
        (∑ u : Multislice (m + 1) c κ, f u) /
          (Fintype.card (Multislice (m + 1) c κ) : ℝ) := rfl
    _ = (∑ I : Fin c, ∑ v : Multislice m c (inductionReducedWeights κ I),
        f (fixedColorExtension p I (hpos I) v)) /
          (Fintype.card (Multislice (m + 1) c κ) : ℝ) := by
      rw [sum_fixedColor_reindex p hpos f]
    _ = ∑ I : Fin c,
        (∑ v : Multislice m c (inductionReducedWeights κ I),
          f (fixedColorExtension p I (hpos I) v)) /
          (Fintype.card (Multislice (m + 1) c κ) : ℝ) := by
      rw [Finset.sum_div]
    _ = ∑ I : Fin c,
        ((Fintype.card (Multislice m c (inductionReducedWeights κ I)) : ℝ) /
          (Fintype.card (Multislice (m + 1) c κ) : ℝ)) *
          Probability.avg (fun v : Multislice m c (inductionReducedWeights κ I) =>
            f (fixedColorExtension p I (hpos I) v)) := by
      apply Finset.sum_congr rfl
      intro I hI
      unfold Probability.avg
      field_simp [hM, hR I]

/-- The reduced fibre has the expected marginal mass `κ I/(m+1)`. -/
theorem fixedColor_card_mul {m c : ℕ} {κ : Fin c → ℕ} (I : Fin c)
    (hsum : ∑ x : Fin c, κ x = m + 1) (hpos : ∀ x, 0 < κ x) :
    Fintype.card (Multislice m c (inductionReducedWeights κ I)) * (m + 1) =
      κ I * Fintype.card (Multislice (m + 1) c κ) := by
  have hredsum : ∑ x : Fin c, inductionReducedWeights κ I x = m := by
    unfold inductionReducedWeights
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = I then 1 else 0) ≤ κ x := by
      intro x hx
      by_cases hxi : x = I
      · have hpos' : 1 ≤ κ I := Nat.succ_le_of_lt (hpos I)
        simpa [hxi] using hpos'
      · simp [hxi]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi : (∑ x : Fin c, if x = I then 1 else 0) = 1 := by simp
    rw [hsum, hi]
    omega
  have hParent := Multislice.card (κ := κ) hsum
  have hRed := Multislice.card (κ := inductionReducedWeights κ I) hredsum
  let prodParent : ℕ := ∏ x : Fin c, Nat.factorial (κ x)
  let prodReduced : ℕ := ∏ x : Fin c, Nat.factorial (inductionReducedWeights κ I x)
  have hprod : (κ I : ℕ) * prodReduced = prodParent := by
    have hrest : (∏ x ∈ (Finset.univ : Finset (Fin c)).erase I,
        Nat.factorial (inductionReducedWeights κ I x)) =
        ∏ x ∈ (Finset.univ : Finset (Fin c)).erase I, Nat.factorial (κ x) := by
      apply Finset.prod_congr rfl
      intro x hx
      have hne : x ≠ I := Finset.ne_of_mem_erase hx
      simp [inductionReducedWeights, hne]
    have hfac : Nat.factorial (κ I) =
        κ I * Nat.factorial (inductionReducedWeights κ I I) := by
      have hsucc : κ I = inductionReducedWeights κ I I + 1 := by
        dsimp [inductionReducedWeights]
        rw [ite_eq_left rfl]
        exact (Nat.sub_add_cancel (Nat.succ_le_of_lt (hpos I))).symm
      rw [hsucc, Nat.factorial_succ]
    dsimp [prodParent, prodReduced]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin c))
      (fun x => Nat.factorial (inductionReducedWeights κ I x)) (Finset.mem_univ I)]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin c))
      (fun x => Nat.factorial (κ x)) (Finset.mem_univ I)]
    calc
      κ I * (Nat.factorial (inductionReducedWeights κ I I) *
          ∏ x ∈ (Finset.univ : Finset (Fin c)).erase I,
            Nat.factorial (inductionReducedWeights κ I x)) =
          (κ I * Nat.factorial (inductionReducedWeights κ I I)) *
            ∏ x ∈ (Finset.univ : Finset (Fin c)).erase I,
              Nat.factorial (inductionReducedWeights κ I x) := by ring
      _ = Nat.factorial (κ I) *
            ∏ x ∈ (Finset.univ : Finset (Fin c)).erase I, Nat.factorial (κ x) := by
        rw [hfac, hrest]
  have hRP : Fintype.card (Multislice m c (inductionReducedWeights κ I)) * prodParent =
      κ I * Nat.factorial m := by
    calc
      Fintype.card (Multislice m c (inductionReducedWeights κ I)) * prodParent =
          Fintype.card (Multislice m c (inductionReducedWeights κ I)) *
            (κ I * prodReduced) := by rw [hprod]
      _ = κ I * (Fintype.card (Multislice m c (inductionReducedWeights κ I)) * prodReduced) := by ring
      _ = κ I * Nat.factorial m := by rw [hRed]
  have hMP : Fintype.card (Multislice (m + 1) c κ) * prodParent =
      (m + 1) * Nat.factorial m := by
    calc
      Fintype.card (Multislice (m + 1) c κ) * prodParent =
          Nat.factorial (m + 1) := hParent
      _ = (m + 1) * Nat.factorial m := by rw [Nat.factorial_succ]
  have hPpos : 0 < prodParent := by
    dsimp [prodParent]
    positivity
  apply Nat.eq_of_mul_eq_mul_right hPpos
  calc
    (Fintype.card (Multislice m c (inductionReducedWeights κ I)) * (m + 1)) * prodParent =
        (m + 1) * (Fintype.card (Multislice m c (inductionReducedWeights κ I)) * prodParent) := by ring
    _ = (m + 1) * (κ I * Nat.factorial m) := by rw [hRP]
    _ = κ I * ((m + 1) * Nat.factorial m) := by ring
    _ = κ I * (Fintype.card (Multislice (m + 1) c κ) * prodParent) := by rw [hMP]
    _ = (κ I * Fintype.card (Multislice (m + 1) c κ)) * prodParent := by ring

/-- The fixed-colour conditional average has the paper's marginal weight `κ I/(m+1)`. -/
theorem avg_eq_sum_fixedColor_weight {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 1) (hpos : ∀ x, 0 < κ x)
    (p : Fin (m + 1)) (f : Multislice (m + 1) c κ → ℝ) :
    Probability.avg f =
      ∑ I : Fin c,
        ((κ I : ℝ) / (m + 1 : ℝ)) *
          Probability.avg (fun v : Multislice m c (inductionReducedWeights κ I) =>
            f (fixedColorExtension p I (hpos I) v)) := by
  have hM : (Fintype.card (Multislice (m + 1) c κ) : ℝ) ≠ 0 := by
    have hp : 0 < Fintype.card (Multislice (m + 1) c κ) :=
      Fintype.card_pos_iff.mpr (Multislice.nonempty hsum)
    exact_mod_cast (Nat.ne_of_gt hp)
  have hmR : (m + 1 : ℝ) ≠ 0 := by
    positivity
  have hratio (I : Fin c) :
      (Fintype.card (Multislice m c (inductionReducedWeights κ I)) : ℝ) /
          (Fintype.card (Multislice (m + 1) c κ) : ℝ) =
        (κ I : ℝ) / (m + 1 : ℝ) := by
    apply (div_eq_div_iff hM hmR).2
    exact_mod_cast (fixedColor_card_mul I hsum hpos)
  rw [avg_eq_sum_fixedColor_cardWeight hsum hpos p f]
  apply Finset.sum_congr rfl
  intro I hI
  rw [hratio I]

/-- The final reassembly in Filmus §3.2.3: once every fixed-colour fibre has been approximated
by a Boolean constant `C I`, those constants form a Boolean dictator of the distinguished
coordinate `p`, with the same weighted error bound. -/
theorem fixedColor_constant_reassembly {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 1) (hpos : ∀ x, 0 < κ x)
    (p : Fin (m + 1)) (f : Multislice (m + 1) c κ → ℝ)
    (C : Fin c → ℝ) (hC : ∀ I, C I = 0 ∨ C I = 1) (η : ℝ)
    (hη : ∑ I : Fin c,
      ((κ I : ℝ) / (m + 1 : ℝ)) *
        Probability.avg (fun v : Multislice m c (inductionReducedWeights κ I) =>
          (f (fixedColorExtension p I (hpos I) v) - C I) ^ 2) ≤ η) :
    ∃ g : Multislice (m + 1) c κ → ℝ, IsBooleanDictator g ∧
      Probability.avg (fun u => (f u - g u) ^ 2) ≤ η := by
  let g : Multislice (m + 1) c κ → ℝ := fun u => C (u.val p)
  have hgdict : IsDictator g := by
    exact Or.inr ⟨p, C, rfl⟩
  have hgbool : IsBooleanFun g := by
    intro u
    exact hC (u.val p)
  refine ⟨g, ⟨hgdict, hgbool⟩, ?_⟩
  have hfixed (I : Fin c) (v : Multislice m c (inductionReducedWeights κ I)) :
      (fixedColorExtension p I (hpos I) v).val p = I := by
    change (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) p)
      (I, (v : Fin m → Fin c)) p = I
    rw [Fin.insertNthEquiv_apply]
    simp
  calc
    Probability.avg (fun u => (f u - g u) ^ 2) =
        ∑ I : Fin c,
          ((κ I : ℝ) / (m + 1 : ℝ)) *
            Probability.avg (fun v : Multislice m c (inductionReducedWeights κ I) =>
              (f (fixedColorExtension p I (hpos I) v) - C I) ^ 2) := by
      rw [avg_eq_sum_fixedColor_weight hsum hpos p]
      apply Finset.sum_congr rfl
      intro I hImem
      apply congrArg (fun z : ℝ => ((κ I : ℝ) / (m + 1 : ℝ)) * z)
      apply congrArg Probability.avg
      funext v
      simp [g, hfixed I v]
    _ ≤ η := hη

/-- A single coordinate sees colour `i` with its prescribed marginal frequency. -/
theorem coordColourEvent_avg {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m) (hm : 0 < m) (j : Fin m) (i : Fin c) :
    Probability.avg (fun u : Multislice m c κ =>
      if u.val j = i then (1 : ℝ) else 0) = (κ i : ℝ) / (m : ℝ) := by
  let : Nonempty (Multislice m c κ) := Multislice.nonempty hsum
  let event : Fin m → Multislice m c κ → ℝ := fun k u =>
    if u.val k = i then (1 : ℝ) else 0
  have hsame (k : Fin m) : Probability.avg (event k) = Probability.avg (event j) := by
    exact coordColourEvent_avg_equiv k j i
  have hpoint (u : Multislice m c κ) :
      ∑ k : Fin m, event k u = (κ i : ℝ) := by
    simpa [event, coordIndicator] using (sum_coordIndicator_coord (κ := κ) i u)
  have hsumavg :
      ∑ k : Fin m, Probability.avg (event k) = (κ i : ℝ) := by
    calc
      ∑ k : Fin m, Probability.avg (event k) =
          Probability.avg (fun u : Multislice m c κ => ∑ k : Fin m, event k u) := by
        exact (Probability.avg_sum_comm (fun u k => event k u)).symm
      _ = Probability.avg (fun _ : Multislice m c κ => (κ i : ℝ)) := by
        apply congrArg Probability.avg
        funext u
        exact hpoint u
      _ = (κ i : ℝ) := Probability.avg_const _
  have hsumconst :
      ∑ k : Fin m, Probability.avg (event k) = (m : ℝ) * Probability.avg (event j) := by
    calc
      ∑ k : Fin m, Probability.avg (event k) = ∑ k : Fin m, Probability.avg (event j) := by
        apply Finset.sum_congr rfl
        intro k _
        exact hsame k
      _ = (m : ℝ) * Probability.avg (event j) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  apply (eq_div_iff hmR).2
  change Probability.avg (event j) * (m : ℝ) = (κ i : ℝ)
  rw [hsumconst] at hsumavg
  linarith

/-- The exact ordered two-coordinate colour-event mass. -/
theorem pairColourEvent_avg {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 1) (hpos : ∀ x, 0 < κ x)
    (j1 j2 : Fin (m + 1)) (hj : j1 ≠ j2) (i1 i2 : Fin c) (hi : i1 ≠ i2) :
    Probability.avg (fun u : Multislice (m + 1) c κ =>
      if u.val j1 = i1 ∧ u.val j2 = i2 then (1 : ℝ) else 0) =
      (κ i1 : ℝ) * (κ i2 : ℝ) /
        ((m + 1 : ℝ) * (m : ℝ)) := by
  have hm : 0 < m := by omega
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hj.symm
  let f : Multislice (m + 1) c κ → ℝ := fun u =>
    if u.val j1 = i1 ∧ u.val j2 = i2 then (1 : ℝ) else 0
  have hredsum : ∑ x : Fin c, inductionReducedWeights κ i1 x = m := by
    unfold inductionReducedWeights
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = i1 then 1 else 0) ≤ κ x := by
      intro x hx
      by_cases hxi : x = i1
      · simpa [hxi] using Nat.succ_le_of_lt (hpos i1)
      · simp [hxi]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi' : (∑ x : Fin c, if x = i1 then 1 else 0) = 1 := by simp
    rw [hsum, hi']
    omega
  have hfixed (I : Fin c) (v : Multislice m c (inductionReducedWeights κ I)) :
      (fixedColorExtension j1 I (hpos I) v).val j1 = I := by
    change (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) j1)
      (I, (v : Fin m → Fin c)) j1 = I
    rw [Fin.insertNthEquiv_apply]
    simp
  have hrest (I : Fin c) (v : Multislice m c (inductionReducedWeights κ I)) :
      (fixedColorExtension j1 I (hpos I) v).val j2 = v.val q := by
    rw [← hq]
    change (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) j1)
      (I, (v : Fin m → Fin c)) (j1.succAbove q) = v.val q
    rw [Fin.insertNthEquiv_apply]
    simp
  have hIeq :
      Probability.avg (fun v : Multislice m c (inductionReducedWeights κ i1) =>
        f (fixedColorExtension j1 i1 (hpos i1) v)) =
        Probability.avg (fun v : Multislice m c (inductionReducedWeights κ i1) =>
          if v.val q = i2 then (1 : ℝ) else 0) := by
    apply congrArg Probability.avg
    funext v
    simp [f, hfixed i1 v, hrest i1 v]
  have hIneq (I : Fin c) (hI : I ≠ i1) :
      Probability.avg (fun v : Multislice m c (inductionReducedWeights κ I) =>
        f (fixedColorExtension j1 I (hpos I) v)) = 0 := by
    unfold Probability.avg
    simp [f, hfixed I, hI]
  change Probability.avg f = _
  rw [avg_eq_sum_fixedColor_weight hsum hpos j1 f]
  rw [Finset.sum_eq_single i1]
  · rw [hIeq, coordColourEvent_avg hredsum hm q i2]
    have hred_i2 : inductionReducedWeights κ i1 i2 = κ i2 := by
      simp [inductionReducedWeights, Ne.symm hi]
    rw [hred_i2]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hm1R : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hmR, hm1R]
  · intro I hImem hI
    rw [hIneq I hI]
    simp
  · simp

/-- The exact ordered two-coordinate same-colour event mass. -/
theorem pairSameColourEvent_avg {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 1) (hpos : ∀ x, 0 < κ x)
    (j1 j2 : Fin (m + 1)) (hj : j1 ≠ j2) (i : Fin c) :
    Probability.avg (fun u : Multislice (m + 1) c κ =>
      if u.val j1 = i ∧ u.val j2 = i then (1 : ℝ) else 0) =
      (κ i : ℝ) * ((κ i - 1 : ℕ) : ℝ) /
        ((m + 1 : ℝ) * (m : ℝ)) := by
  have hm : 0 < m := by omega
  obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hj.symm
  let f : Multislice (m + 1) c κ → ℝ := fun u =>
    if u.val j1 = i ∧ u.val j2 = i then (1 : ℝ) else 0
  have hredsum : ∑ x : Fin c, inductionReducedWeights κ i x = m := by
    unfold inductionReducedWeights
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = i then 1 else 0) ≤ κ x := by
      intro x hx
      by_cases hxi : x = i
      · simpa [hxi] using Nat.succ_le_of_lt (hpos i)
      · simp [hxi]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi' : (∑ x : Fin c, if x = i then 1 else 0) = 1 := by simp
    rw [hsum, hi']
    omega
  have hfixed (I : Fin c) (v : Multislice m c (inductionReducedWeights κ I)) :
      (fixedColorExtension j1 I (hpos I) v).val j1 = I := by
    change (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) j1)
      (I, (v : Fin m → Fin c)) j1 = I
    rw [Fin.insertNthEquiv_apply]
    simp
  have hrest (I : Fin c) (v : Multislice m c (inductionReducedWeights κ I)) :
      (fixedColorExtension j1 I (hpos I) v).val j2 = v.val q := by
    rw [← hq]
    change (Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin c) j1)
      (I, (v : Fin m → Fin c)) (j1.succAbove q) = v.val q
    rw [Fin.insertNthEquiv_apply]
    simp
  have hIeq :
      Probability.avg (fun v : Multislice m c (inductionReducedWeights κ i) =>
        f (fixedColorExtension j1 i (hpos i) v)) =
        Probability.avg (fun v : Multislice m c (inductionReducedWeights κ i) =>
          if v.val q = i then (1 : ℝ) else 0) := by
    apply congrArg Probability.avg
    funext v
    simp [f, hfixed i v, hrest i v]
  have hIneq (I : Fin c) (hI : I ≠ i) :
      Probability.avg (fun v : Multislice m c (inductionReducedWeights κ I) =>
        f (fixedColorExtension j1 I (hpos I) v)) = 0 := by
    unfold Probability.avg
    simp [f, hfixed I, hI]
  change Probability.avg f = _
  rw [avg_eq_sum_fixedColor_weight hsum hpos j1 f]
  rw [Finset.sum_eq_single i]
  · rw [hIeq, coordColourEvent_avg hredsum hm q i]
    have hred_i : inductionReducedWeights κ i i = κ i - 1 := by
      simp [inductionReducedWeights]
    rw [hred_i]
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
    have hm1R : (m + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hmR, hm1R]
  · intro I hImem hI
    rw [hIneq I hI]
    simp
  · simp

/-- The exact ordered four-coordinate colour-event mass used by the double-transposition step
in Filmus §3.2.1. -/
theorem fourColourEvent_avg {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 4) (hpos2 : ∀ x, 2 ≤ κ x)
    (j1 j2 j3 j4 : Fin (m + 4))
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h14 : j1 ≠ j4)
    (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4)
    (i1 i2 r : Fin c) (hi1r : i1 ≠ r) (hi1i2 : i1 ≠ i2)
    (hi2r : i2 ≠ r) :
    Probability.avg (fun u : Multislice (m + 4) c κ =>
      if u.val j1 = i1 ∧ u.val j2 = r ∧ u.val j3 = i2 ∧ u.val j4 = r then
        (1 : ℝ) else 0) =
      (κ i1 : ℝ) * (κ i2 : ℝ) * (κ r : ℝ) * ((κ r - 1 : ℕ) : ℝ) /
        ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
  classical
  have hcard : 4 ≤ m + 4 := by
    have hset : ({j1, j2, j3, j4} : Finset (Fin (m + 4))).card = 4 := by
      simp [h12, h13, h14, h23, h24, h34]
    have hle := Finset.card_le_univ ({j1, j2, j3, j4} : Finset (Fin (m + 4)))
    have hle' : ({j1, j2, j3, j4} : Finset (Fin (m + 4))).card ≤ m + 4 := by
      simpa using hle
    rw [hset] at hle'
    omega
  have hpos : ∀ x, 0 < κ x := by
    intro x
    have hx := hpos2 x
    omega
  obtain ⟨q2, hq2⟩ := Fin.exists_succAbove_eq h12.symm
  obtain ⟨q3, hq3⟩ := Fin.exists_succAbove_eq h13.symm
  obtain ⟨q4, hq4⟩ := Fin.exists_succAbove_eq h14.symm
  have hq23 : q2 ≠ q3 := by
    intro h
    apply h23
    rw [← hq2, ← hq3, h]
  have hq24 : q2 ≠ q4 := by
    intro h
    apply h24
    rw [← hq2, ← hq4, h]
  obtain ⟨r3, hr3⟩ := Fin.exists_succAbove_eq hq23.symm
  obtain ⟨r4, hr4⟩ := Fin.exists_succAbove_eq hq24.symm
  have hr34 : r3 ≠ r4 := by
    intro h
    apply h34
    rw [← hq3, ← hq4, ← hr3, ← hr4, h]
  let κ1 : Fin c → ℕ := inductionReducedWeights κ i1
  let κ2 : Fin c → ℕ := inductionReducedWeights κ1 r
  have hsum1 : ∑ x : Fin c, κ1 x = m + 3 := by
    dsimp [κ1, inductionReducedWeights]
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = i1 then 1 else 0) ≤ κ x := by
      intro x hx
      by_cases hxi : x = i1
      · simpa [hxi] using Nat.succ_le_of_lt (hpos i1)
      · simp [hxi]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi : (∑ x : Fin c, if x = i1 then 1 else 0) = 1 := by simp
    rw [hsum, hi]
    omega
  have hpos1 : ∀ x, 0 < κ1 x := by
    intro x
    by_cases hxi : x = i1
    · simp [κ1, inductionReducedWeights, hxi]
      have hi := hpos2 i1
      omega
    · simp [κ1, inductionReducedWeights, hxi, hpos x]
  have hsum2 : ∑ x : Fin c, κ2 x = m + 2 := by
    dsimp [κ2, inductionReducedWeights]
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = r then 1 else 0) ≤ κ1 x := by
      intro x hx
      by_cases hxr : x = r
      · simpa [hxr] using Nat.succ_le_of_lt (hpos1 r)
      · simp [hxr]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi : (∑ x : Fin c, if x = r then 1 else 0) = 1 := by simp
    rw [hsum1, hi]
    omega
  have hpos2red : ∀ x, 0 < κ2 x := by
    intro x
    by_cases hxr : x = r
    · subst x
      simp [κ2, κ1, inductionReducedWeights, Ne.symm hi1r]
      have hr := hpos2 r
      omega
    · simp [κ2, inductionReducedWeights, hxr, hpos1 x]
  let event : Multislice (m + 4) c κ → ℝ := fun u =>
    if u.val j1 = i1 ∧ u.val j2 = r ∧ u.val j3 = i2 ∧ u.val j4 = r then 1 else 0
  let event2 : Multislice (m + 3) c κ1 → ℝ := fun v =>
    if v.val q2 = r ∧ v.val q3 = i2 ∧ v.val q4 = r then 1 else 0
  have hfixed1 (I : Fin c)
      (v : Multislice (m + 3) c (inductionReducedWeights κ I)) :
      (fixedColorExtension j1 I (hpos I) v).val j1 = I := by
    change (Fin.insertNthEquiv (fun _ : Fin (m + 4) => Fin c) j1)
      (I, (v : Fin (m + 3) → Fin c)) j1 = I
    rw [Fin.insertNthEquiv_apply]
    simp
  have hrest1 (I : Fin c)
      (v : Multislice (m + 3) c (inductionReducedWeights κ I)) (q : Fin (m + 3))
      (j : Fin (m + 4)) (hq : j1.succAbove q = j) :
      (fixedColorExtension j1 I (hpos I) v).val j = v.val q := by
    rw [← hq]
    change (Fin.insertNthEquiv (fun _ : Fin (m + 4) => Fin c) j1)
      (I, (v : Fin (m + 3) → Fin c)) (j1.succAbove q) = v.val q
    rw [Fin.insertNthEquiv_apply]
    simp
  have hIeq1 :
      Probability.avg (fun v : Multislice (m + 3) c κ1 =>
        event (fixedColorExtension j1 i1 (hpos i1) v)) = Probability.avg event2 := by
    apply congrArg Probability.avg
    funext v
    simp [event, event2, hfixed1 i1 v, hrest1 i1 v q2 j2 hq2,
      hrest1 i1 v q3 j3 hq3, hrest1 i1 v q4 j4 hq4]
  have hIneq1 (I : Fin c) (hI : I ≠ i1) :
      Probability.avg (fun v : Multislice (m + 3) c (inductionReducedWeights κ I) =>
        event (fixedColorExtension j1 I (hpos I) v)) = 0 := by
    unfold Probability.avg
    simp [event, hfixed1 I, hI]
  have hfixed2 (v : Multislice (m + 2) c κ2) :
      (fixedColorExtension q2 r (hpos1 r) v).val q2 = r := by
    change (Fin.insertNthEquiv (fun _ : Fin (m + 3) => Fin c) q2)
      (r, (v : Fin (m + 2) → Fin c)) q2 = r
    rw [Fin.insertNthEquiv_apply]
    simp
  have hrest2 (v : Multislice (m + 2) c κ2) (q : Fin (m + 2))
      (j : Fin (m + 3)) (hq : q2.succAbove q = j) :
      (fixedColorExtension q2 r (hpos1 r) v).val j = v.val q := by
    rw [← hq]
    change (Fin.insertNthEquiv (fun _ : Fin (m + 3) => Fin c) q2)
      (r, (v : Fin (m + 2) → Fin c)) (q2.succAbove q) = v.val q
    rw [Fin.insertNthEquiv_apply]
    simp
  have hIeq2 :
      Probability.avg (fun v : Multislice (m + 2) c κ2 =>
        (if (fixedColorExtension q2 r (hpos1 r) v).val q2 = r ∧
            (fixedColorExtension q2 r (hpos1 r) v).val q3 = i2 ∧
            (fixedColorExtension q2 r (hpos1 r) v).val q4 = r then (1 : ℝ) else 0)) =
        Probability.avg (fun v : Multislice (m + 2) c κ2 =>
          if v.val r3 = i2 ∧ v.val r4 = r then (1 : ℝ) else 0) := by
    apply congrArg Probability.avg
    funext v
    simp [hfixed2 v, hrest2 v r3 q3 hr3, hrest2 v r4 q4 hr4]
  have hIneq2 (I : Fin c) (hI : I ≠ r) :
      Probability.avg (fun v : Multislice (m + 2) c (inductionReducedWeights κ1 I) =>
        (if (fixedColorExtension q2 I (hpos1 I) v).val q2 = r ∧
            (fixedColorExtension q2 I (hpos1 I) v).val q3 = i2 ∧
            (fixedColorExtension q2 I (hpos1 I) v).val q4 = r then (1 : ℝ) else 0)) = 0 := by
    unfold Probability.avg
    have hfixed2I (v : Multislice (m + 2) c (inductionReducedWeights κ1 I)) :
        (fixedColorExtension q2 I (hpos1 I) v).val q2 = I := by
      change (Fin.insertNthEquiv (fun _ : Fin (m + 3) => Fin c) q2)
        (I, (v : Fin (m + 2) → Fin c)) q2 = I
      rw [Fin.insertNthEquiv_apply]
      simp
    simp [hfixed2I, hI]
  have hpair :
      Probability.avg (fun v : Multislice (m + 2) c κ2 =>
        if v.val r3 = i2 ∧ v.val r4 = r then (1 : ℝ) else 0) =
        (κ2 i2 : ℝ) * (κ2 r : ℝ) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have hp := pairColourEvent_avg (m := m + 1) (κ := κ2) hsum2 hpos2red
      r3 r4 hr34 i2 r hi2r
    convert hp using 1;
      norm_num [Nat.cast_add, Nat.cast_one];
      ring
  have hκ1r : κ1 r = κ r := by
    dsimp [κ1, inductionReducedWeights]
    simp [Ne.symm hi1r]
  have hκ2i2 : κ2 i2 = κ i2 := by
    dsimp [κ2, κ1, inductionReducedWeights]
    simp [Ne.symm hi1i2, hi2r]
  have hκ2r : κ2 r = κ r - 1 := by
    dsimp [κ2, κ1, inductionReducedWeights]
    simp [Ne.symm hi1r]
  have houter := avg_eq_sum_fixedColor_weight hsum hpos j1 event
  rw [houter]
  rw [Finset.sum_eq_single i1]
  · rw [hIeq1]
    have hmiddle := avg_eq_sum_fixedColor_weight hsum1 hpos1 q2 event2
    rw [hmiddle]
    rw [Finset.sum_eq_single r]
    · rw [hIeq2, hpair, hκ1r, hκ2i2, hκ2r]
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
      have hm3 : (m + 3 : ℝ) ≠ 0 := by positivity
      have hm4 : (m + 4 : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hm2, hm3, hm4];
        norm_num [Nat.cast_add, Nat.cast_one];
        ring_nf;
        simp
    · intro I hImem hI
      rw [hIneq2 I hI]
      simp
    · simp
  · intro I hImem hI
    rw [hIneq1 I hI]
    simp
  · simp

/-- The exact ordered four-coordinate event mass when the two exceptional colours coincide. -/
theorem fourSameColourEvent_avg {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 4) (hpos2 : ∀ x, 2 ≤ κ x)
    (j1 j2 j3 j4 : Fin (m + 4))
    (h12 : j1 ≠ j2) (h13 : j1 ≠ j3) (h14 : j1 ≠ j4)
    (h23 : j2 ≠ j3) (h24 : j2 ≠ j4) (h34 : j3 ≠ j4)
    (i r : Fin c) (hir : i ≠ r) :
    Probability.avg (fun u : Multislice (m + 4) c κ =>
      if u.val j1 = i ∧ u.val j2 = r ∧ u.val j3 = i ∧ u.val j4 = r then (1 : ℝ) else 0) =
      (κ i : ℝ) * ((κ i - 1 : ℕ) : ℝ) * (κ r : ℝ) * ((κ r - 1 : ℕ) : ℝ) /
        ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
  classical
  have hcard : 4 ≤ m + 4 := by
    have hset : ({j1, j2, j3, j4} : Finset (Fin (m + 4))).card = 4 := by
      simp [h12, h13, h14, h23, h24, h34]
    have hle := Finset.card_le_univ ({j1, j2, j3, j4} : Finset (Fin (m + 4)))
    have hle' : ({j1, j2, j3, j4} : Finset (Fin (m + 4))).card ≤ m + 4 := by
      simpa using hle
    rw [hset] at hle'
    omega
  have hpos : ∀ x, 0 < κ x := by
    intro x
    have hx := hpos2 x
    omega
  obtain ⟨q2, hq2⟩ := Fin.exists_succAbove_eq h12.symm
  obtain ⟨q3, hq3⟩ := Fin.exists_succAbove_eq h13.symm
  obtain ⟨q4, hq4⟩ := Fin.exists_succAbove_eq h14.symm
  have hq23 : q2 ≠ q3 := by
    intro h
    apply h23
    rw [← hq2, ← hq3, h]
  have hq24 : q2 ≠ q4 := by
    intro h
    apply h24
    rw [← hq2, ← hq4, h]
  obtain ⟨r3, hr3⟩ := Fin.exists_succAbove_eq hq23.symm
  obtain ⟨r4, hr4⟩ := Fin.exists_succAbove_eq hq24.symm
  have hr34 : r3 ≠ r4 := by
    intro h
    apply h34
    rw [← hq3, ← hq4, ← hr3, ← hr4, h]
  let κ1 : Fin c → ℕ := inductionReducedWeights κ i
  let κ2 : Fin c → ℕ := inductionReducedWeights κ1 r
  have hsum1 : ∑ x : Fin c, κ1 x = m + 3 := by
    dsimp [κ1, inductionReducedWeights]
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = i then 1 else 0) ≤ κ x := by
      intro x hx
      by_cases hxi : x = i
      · simpa [hxi] using Nat.succ_le_of_lt (hpos i)
      · simp [hxi]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi : (∑ x : Fin c, if x = i then 1 else 0) = 1 := by simp
    rw [hsum, hi]
    omega
  have hpos1 : ∀ x, 0 < κ1 x := by
    intro x
    by_cases hxi : x = i
    · simp [κ1, inductionReducedWeights, hxi]
      have hi := hpos2 i
      omega
    · simp [κ1, inductionReducedWeights, hxi, hpos x]
  have hsum2 : ∑ x : Fin c, κ2 x = m + 2 := by
    dsimp [κ2, inductionReducedWeights]
    have hle : ∀ x ∈ (Finset.univ : Finset (Fin c)),
        (if x = r then 1 else 0) ≤ κ1 x := by
      intro x hx
      by_cases hxr : x = r
      · simpa [hxr] using Nat.succ_le_of_lt (hpos1 r)
      · simp [hxr]
    rw [Finset.sum_tsub_distrib (s := (Finset.univ : Finset (Fin c))) hle]
    have hi : (∑ x : Fin c, if x = r then 1 else 0) = 1 := by simp
    rw [hsum1, hi]
    omega
  have hpos2red : ∀ x, 0 < κ2 x := by
    intro x
    by_cases hxr : x = r
    · subst x
      simp [κ2, κ1, inductionReducedWeights, Ne.symm hir]
      have hr := hpos2 r
      omega
    · simp [κ2, inductionReducedWeights, hxr, hpos1 x]
  let event : Multislice (m + 4) c κ → ℝ := fun u =>
    if u.val j1 = i ∧ u.val j2 = r ∧ u.val j3 = i ∧ u.val j4 = r then 1 else 0
  let event2 : Multislice (m + 3) c κ1 → ℝ := fun v =>
    if v.val q2 = r ∧ v.val q3 = i ∧ v.val q4 = r then 1 else 0
  have hfixed1 (I : Fin c)
      (v : Multislice (m + 3) c (inductionReducedWeights κ I)) :
      (fixedColorExtension j1 I (hpos I) v).val j1 = I := by
    change (Fin.insertNthEquiv (fun _ : Fin (m + 4) => Fin c) j1)
      (I, (v : Fin (m + 3) → Fin c)) j1 = I
    rw [Fin.insertNthEquiv_apply]
    simp
  have hrest1 (I : Fin c)
      (v : Multislice (m + 3) c (inductionReducedWeights κ I)) (q : Fin (m + 3))
      (j : Fin (m + 4)) (hq : j1.succAbove q = j) :
      (fixedColorExtension j1 I (hpos I) v).val j = v.val q := by
    rw [← hq]
    change (Fin.insertNthEquiv (fun _ : Fin (m + 4) => Fin c) j1)
      (I, (v : Fin (m + 3) → Fin c)) (j1.succAbove q) = v.val q
    rw [Fin.insertNthEquiv_apply]
    simp
  have hIeq1 :
      Probability.avg (fun v : Multislice (m + 3) c κ1 =>
        event (fixedColorExtension j1 i (hpos i) v)) = Probability.avg event2 := by
    apply congrArg Probability.avg
    funext v
    simp [event, event2, hfixed1 i v, hrest1 i v q2 j2 hq2,
      hrest1 i v q3 j3 hq3, hrest1 i v q4 j4 hq4]
  have hIneq1 (I : Fin c) (hI : I ≠ i) :
      Probability.avg (fun v : Multislice (m + 3) c (inductionReducedWeights κ I) =>
        event (fixedColorExtension j1 I (hpos I) v)) = 0 := by
    unfold Probability.avg
    simp [event, hfixed1 I, hI]
  have hfixed2 (v : Multislice (m + 2) c κ2) :
      (fixedColorExtension q2 r (hpos1 r) v).val q2 = r := by
    change (Fin.insertNthEquiv (fun _ : Fin (m + 3) => Fin c) q2)
      (r, (v : Fin (m + 2) → Fin c)) q2 = r
    rw [Fin.insertNthEquiv_apply]
    simp
  have hrest2 (v : Multislice (m + 2) c κ2) (q : Fin (m + 2))
      (j : Fin (m + 3)) (hq : q2.succAbove q = j) :
      (fixedColorExtension q2 r (hpos1 r) v).val j = v.val q := by
    rw [← hq]
    change (Fin.insertNthEquiv (fun _ : Fin (m + 3) => Fin c) q2)
      (r, (v : Fin (m + 2) → Fin c)) (q2.succAbove q) = v.val q
    rw [Fin.insertNthEquiv_apply]
    simp
  have hIeq2 :
      Probability.avg (fun v : Multislice (m + 2) c κ2 =>
        (if (fixedColorExtension q2 r (hpos1 r) v).val q2 = r ∧
            (fixedColorExtension q2 r (hpos1 r) v).val q3 = i ∧
            (fixedColorExtension q2 r (hpos1 r) v).val q4 = r then (1 : ℝ) else 0)) =
        Probability.avg (fun v : Multislice (m + 2) c κ2 =>
          if v.val r3 = i ∧ v.val r4 = r then (1 : ℝ) else 0) := by
    apply congrArg Probability.avg
    funext v
    simp [hfixed2 v, hrest2 v r3 q3 hr3, hrest2 v r4 q4 hr4]
  have hIneq2 (I : Fin c) (hI : I ≠ r) :
      Probability.avg (fun v : Multislice (m + 2) c (inductionReducedWeights κ1 I) =>
        (if (fixedColorExtension q2 I (hpos1 I) v).val q2 = r ∧
            (fixedColorExtension q2 I (hpos1 I) v).val q3 = i ∧
            (fixedColorExtension q2 I (hpos1 I) v).val q4 = r then (1 : ℝ) else 0)) = 0 := by
    unfold Probability.avg
    have hfixed2I (v : Multislice (m + 2) c (inductionReducedWeights κ1 I)) :
        (fixedColorExtension q2 I (hpos1 I) v).val q2 = I := by
      change (Fin.insertNthEquiv (fun _ : Fin (m + 3) => Fin c) q2)
        (I, (v : Fin (m + 2) → Fin c)) q2 = I
      rw [Fin.insertNthEquiv_apply]
      simp
    simp [hfixed2I, hI]
  have hpair :
      Probability.avg (fun v : Multislice (m + 2) c κ2 =>
        if v.val r3 = i ∧ v.val r4 = r then (1 : ℝ) else 0) =
        (κ2 i : ℝ) * (κ2 r : ℝ) /
          (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    have hp := pairColourEvent_avg (m := m + 1) (κ := κ2) hsum2 hpos2red
      r3 r4 hr34 i r hir
    convert hp using 1;
      norm_num [Nat.cast_add, Nat.cast_one];
      ring
  have hκ1r : κ1 r = κ r := by
    dsimp [κ1, inductionReducedWeights]
    simp [Ne.symm hir]
  have hκ2i : κ2 i = κ i - 1 := by
    dsimp [κ2, κ1, inductionReducedWeights]
    simp [hir]
  have hκ2r : κ2 r = κ r - 1 := by
    dsimp [κ2, κ1, inductionReducedWeights]
    simp [Ne.symm hir]
  have houter := avg_eq_sum_fixedColor_weight hsum hpos j1 event
  rw [houter]
  rw [Finset.sum_eq_single i]
  · rw [hIeq1]
    have hmiddle := avg_eq_sum_fixedColor_weight hsum1 hpos1 q2 event2
    rw [hmiddle]
    rw [Finset.sum_eq_single r]
    · rw [hIeq2, hpair, hκ1r, hκ2i, hκ2r]
      have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
      have hm2 : (m + 2 : ℝ) ≠ 0 := by positivity
      have hm3 : (m + 3 : ℝ) ≠ 0 := by positivity
      have hm4 : (m + 4 : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hm2, hm3, hm4];
        norm_num [Nat.cast_add, Nat.cast_one];
        ring_nf;
        simp
    · intro I hImem hI
      rw [hIneq2 I hI]
      simp
    · simp
  · intro I hImem hI
    rw [hIneq1 I hI]
    simp
  · simp

/-- The affine evaluation after two disjoint transpositions. This signed expression is the one
used in the four-coordinate pattern contradiction. -/
theorem doubleSwap_coeffEval {n c : ℕ} {κ : Fin c → ℕ}
    (a : Fin n → Fin c → ℝ) (u : Multislice n c κ)
    (J1 j1 J2 j2 : Fin n)
    (hJ1j1 : J1 ≠ j1) (hJ2j2 : J2 ≠ j2)
    (hJ1J2 : J1 ≠ J2) (hJ1j2 : J1 ≠ j2)
    (hj1J2 : j1 ≠ J2) (hj1j2 : j1 ≠ j2) :
    (∑ j, a j (u.val j)) -
        ∑ j, a j ((transposeCoords J2 j2 (transposeCoords J1 j1 u)).val j) =
      (a J1 (u.val J1) - a J1 (u.val j1) - a j1 (u.val J1) + a j1 (u.val j1)) +
        (a J2 (u.val J2) - a J2 (u.val j2) - a j2 (u.val J2) + a j2 (u.val j2)) := by
  calc
    (∑ j, a j (u.val j)) -
          ∑ j, a j ((transposeCoords J2 j2 (transposeCoords J1 j1 u)).val j) =
        ((∑ j, a j (u.val j)) -
          ∑ j, a j ((transposeCoords J1 j1 u).val j)) +
          ((∑ j, a j ((transposeCoords J1 j1 u).val j)) -
            ∑ j, a j ((transposeCoords J2 j2 (transposeCoords J1 j1 u)).val j)) := by ring
    _ = (a J1 (u.val J1) - a J1 (u.val j1) - a j1 (u.val J1) + a j1 (u.val j1)) +
          (a J2 ((transposeCoords J1 j1 u).val J2) -
            a J2 ((transposeCoords J1 j1 u).val j2) -
            a j2 ((transposeCoords J1 j1 u).val J2) +
            a j2 ((transposeCoords J1 j1 u).val j2)) := by
      rw [coeffEval_sub_transpose a u hJ1j1,
        coeffEval_sub_transpose a (transposeCoords J1 j1 u) hJ2j2]
    _ = (a J1 (u.val J1) - a J1 (u.val j1) - a j1 (u.val J1) + a j1 (u.val j1)) +
          (a J2 (u.val J2) - a J2 (u.val j2) - a j2 (u.val J2) + a j2 (u.val j2)) := by
      simp [transposeCoords, permAction,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hJ1J2) (Ne.symm hj1J2),
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hJ1j2) (Ne.symm hj1j2)]

/-- A midpoint pattern difference gives a signed rectangle close to `+1` after orienting the two
rows. -/
theorem coefficient_rectangle_near_one {n c : ℕ}
    (coeff : Fin n → Fin c → ℝ) (base : Fin c → ℝ) (pattern : Fin n → Fin c → Bool)
    (δ : ℝ) (hrows : ∀ j i,
      (coeff j i - base i - (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (A B : Fin n) (i : Fin c)
    (hA : pattern A i = true) (hB : pattern B i = false) :
    (coeff A i - coeff B i - 1) ^ 2 ≤ 4 * δ := by
  have hA' := hrows A i
  have hB' := hrows B i
  simp [hA, hB] at hA' hB'
  nlinarith [sq_nonneg ((coeff A i - base i - 1) + (coeff B i - base i))]

/-- Two oriented rectangles close to `+1` force their sum away from the three-point set
`{0, -1, 1}`. -/
theorem doubleSwap_endpoint {x y δ : ℝ}
    (hδ : δ ≤ 1 / 256) (hx : (x - 1) ^ 2 ≤ 4 * δ) (hy : (y - 1) ^ 2 ≤ 4 * δ) :
    (1 / 2 : ℝ) ≤ distToSet (x + y) ({0, -1, 1} : Finset ℝ) ^ 2 := by
  have hxsmall : (x - 1) ^ 2 ≤ 1 / 64 := by nlinarith
  have hysmall : (y - 1) ^ 2 ≤ 1 / 64 := by nlinarith
  have hxlower : (7 / 8 : ℝ) ≤ x := by nlinarith [sq_nonneg (x - 1)]
  have hylower : (7 / 8 : ℝ) ≤ y := by nlinarith [sq_nonneg (y - 1)]
  have hsum : (7 / 4 : ℝ) ≤ x + y := by linarith
  rw [distToSet_zero_pm_one_sq]
  split_ifs with hneg hpos
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (x + y - 1)]

/-- Eliminate the last colour using the per-coordinate indicator identity. The resulting
coefficients on the first `c` colours are the paper's reference-colour form. -/
theorem referenceFree_affine_rewrite {n c : ℕ} {κ : Fin (c + 1) → ℕ}
    (a0 : ℝ) (a : Fin n → Fin (c + 1) → ℝ)
    (u : Multislice n (c + 1) κ) :
    a0 + ∑ j : Fin n, ∑ k : Fin (c + 1), a j k * coordIndicator j k u =
      (a0 + ∑ j : Fin n, a j (Fin.last c)) +
        ∑ j : Fin n, ∑ i : Fin c,
          (a j i.castSucc - a j (Fin.last c)) * coordIndicator j i.castSucc u := by
  have hcol (j : Fin n) :
      (∑ i : Fin c, coordIndicator j i.castSucc u) +
          coordIndicator j (Fin.last c) u = 1 := by
    simpa [Fin.sum_univ_castSucc] using (sum_coordIndicator_colour j u)
  calc
    a0 + ∑ j : Fin n, ∑ k : Fin (c + 1), a j k * coordIndicator j k u =
        a0 + ∑ j : Fin n, (a j (Fin.last c) +
          ∑ i : Fin c, (a j i.castSucc - a j (Fin.last c)) * coordIndicator j i.castSucc u) := by
      apply congrArg (fun z : ℝ => a0 + z)
      apply Finset.sum_congr rfl
      intro j hj
      rw [Fin.sum_univ_castSucc]
      have hc := hcol j
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib]
      rw [← Finset.mul_sum]
      linear_combination (a j (Fin.last c)) * hc
    _ = (a0 + ∑ j : Fin n, a j (Fin.last c)) +
          ∑ j : Fin n, ∑ i : Fin c,
            (a j i.castSucc - a j (Fin.last c)) * coordIndicator j i.castSucc u := by
      rw [Finset.sum_add_distrib]
      ring

/-- Orient a pair of rows whose pattern bit differs from a repeated pattern so that the resulting
signed rectangle is close to `+1`. -/
theorem orient_pattern_pair {n c : ℕ}
    (pattern : Fin n → Fin c → Bool) (v : Fin c → Bool)
    (J j : Fin n) (hj : pattern j = v)
    (i : Fin c) (hi : pattern J i ≠ v i) :
    ∃ A B : Fin n,
      ((A = J ∧ B = j) ∨ (A = j ∧ B = J)) ∧
        pattern A i = true ∧ pattern B i = false := by
  have hji : pattern j i = v i := by rw [hj]
  by_cases hv : v i = true
  · have hJnot : pattern J i ≠ true := by
      intro htrue
      apply hi
      rw [htrue, hv]
    have hJfalse : pattern J i = false := Bool.eq_false_of_not_eq_true hJnot
    have hjtrue : pattern j i = true := hji.trans hv
    refine ⟨j, J, Or.inr ⟨rfl, rfl⟩, hjtrue, hJfalse⟩
  · have hvfalse : v i = false := Bool.eq_false_of_not_eq_true hv
    have hJnot : pattern J i ≠ false := by
      intro hfalse
      apply hi
      rw [hfalse, hvfalse]
    have hJtrue : pattern J i = true := Bool.eq_true_of_not_eq_false hJnot
    have hjfalse : pattern j i = false := hji.trans hvfalse
    refine ⟨J, j, Or.inl ⟨rfl, rfl⟩, hJtrue, hjfalse⟩

/-- The four-coordinate event has the same coefficient-distance upper bound as the
two-coordinate rectangle, now for the sum over the double transposition. -/
theorem doubleSwap_event_dist_bound {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 4) (hpos2 : ∀ x, 2 ≤ κ x)
    (f : Multislice (m + 4) c κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin (m + 4) → Fin c → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin (m + 4),
      ∑ i : Fin c, a j i * coordIndicator j i u)
    (J1 j1 J2 j2 : Fin (m + 4))
    (hJ1j1 : J1 ≠ j1) (hJ2j2 : J2 ≠ j2)
    (hJ1J2 : J1 ≠ J2) (hJ1j2 : J1 ≠ j2)
    (hj1J2 : j1 ≠ J2) (hj1j2 : j1 ≠ j2)
    (i1 i2 r : Fin c) (hi1r : i1 ≠ r) (hi1i2 : i1 ≠ i2)
    (hi2r : i2 ≠ r) :
    distToSet (a J1 i1 - a J1 r - a j1 i1 + a j1 r +
        (a J2 i2 - a J2 r - a j2 i2 + a j2 r))
        ({0, -1, 1} : Finset ℝ) ^ 2 ≤
      4 * ε /
        ((κ i1 : ℝ) * (κ i2 : ℝ) * (κ r : ℝ) * ((κ r - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) := by
  let rect : ℝ := a J1 i1 - a J1 r - a j1 i1 + a j1 r +
    (a J2 i2 - a J2 r - a j2 i2 + a j2 r)
  let err : Multislice (m + 4) c κ → ℝ := fun u =>
    distToSet (f u) ({0, 1} : Finset ℝ) ^ 2
  let event : Multislice (m + 4) c κ → ℝ := fun u =>
    if u.val J1 = i1 ∧ u.val j1 = r ∧ u.val J2 = i2 ∧ u.val j2 = r then (1 : ℝ) else 0
  have htrans (u : Multislice (m + 4) c κ) :
      f u - f (transposeCoords J2 j2 (transposeCoords J1 j1 u)) =
        (a J1 (u.val J1) - a J1 (u.val j1) - a j1 (u.val J1) + a j1 (u.val j1)) +
          (a J2 (u.val J2) - a J2 (u.val j2) - a j2 (u.val J2) + a j2 (u.val j2)) := by
    rw [hrepr]
    simp only [sum_coeff_mul_coordIndicator]
    linarith [doubleSwap_coeffEval a u J1 j1 J2 j2 hJ1j1 hJ2j2 hJ1J2 hJ1j2 hj1J2 hj1j2]
  have hpoint (u : Multislice (m + 4) c κ) :
      (1 / 2 : ℝ) * distToSet rect ({0, -1, 1} : Finset ℝ) ^ 2 * event u ≤
        err u + err (transposeCoords J2 j2 (transposeCoords J1 j1 u)) := by
    by_cases hevent : u.val J1 = i1 ∧ u.val j1 = r ∧ u.val J2 = i2 ∧ u.val j2 = r
    · dsimp [event]
      rw [ite_eq_left hevent, mul_one]
      have hrect :
          f u - f (transposeCoords J2 j2 (transposeCoords J1 j1 u)) = rect := by
        rw [htrans u]
        simp [rect, hevent.1, hevent.2.1, hevent.2.2.1, hevent.2.2.2]
      have hdist := distToSet_sub_sq_lower_bound (f u)
        (f (transposeCoords J2 j2 (transposeCoords J1 j1 u)))
      rw [hrect] at hdist
      simpa [err] using hdist
    · dsimp [event]
      rw [ite_eq_right hevent, mul_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have havgSwap :
      Probability.avg (fun u => err (transposeCoords J2 j2 (transposeCoords J1 j1 u))) = Probability.avg err := by
    calc
      Probability.avg (fun u => err (transposeCoords J2 j2 (transposeCoords J1 j1 u))) =
          Probability.avg (fun u => (fun v => err (transposeCoords J2 j2 v))
            (permAction (Equiv.swap J1 j1) u)) := by
              rfl
      _ = Probability.avg (fun v => err (transposeCoords J2 j2 v)) :=
        avg_permAction (Equiv.swap J1 j1) (fun v => err (transposeCoords J2 j2 v))
      _ = Probability.avg err := by
        change Probability.avg (fun v => err (permAction (Equiv.swap J2 j2) v)) = Probability.avg err
        exact avg_permAction (Equiv.swap J2 j2) err
  have haggregate := Probability.avg_le_avg hpoint
  have hprob := fourColourEvent_avg hsum hpos2 J1 j1 J2 j2
    hJ1j1 hJ1J2 hJ1j2 hj1J2 hj1j2 hJ2j2 i1 i2 r hi1r hi1i2 hi2r
  rw [Probability.avg_mul_left, Probability.avg_add, havgSwap, hprob] at haggregate
  have hnonneg : 0 ≤ Probability.avg err := by
    unfold Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
    · positivity
  have hε : 0 ≤ ε := by linarith [herror, hnonneg]
  have hprobpos : 0 <
      (κ i1 : ℝ) * (κ i2 : ℝ) * (κ r : ℝ) * ((κ r - 1 : ℕ) : ℝ) /
        ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
    have hi1 := hpos2 i1
    have hi2 := hpos2 i2
    have hr := hpos2 r
    have hi1R : 0 < (κ i1 : ℝ) := by exact_mod_cast (show 0 < κ i1 by omega)
    have hi2R : 0 < (κ i2 : ℝ) := by exact_mod_cast (show 0 < κ i2 by omega)
    have hrR : 0 < (κ r : ℝ) := by exact_mod_cast (show 0 < κ r by omega)
    have hrm1 : 0 < ((κ r - 1 : ℕ) : ℝ) := by
      have : 1 < κ r := by omega
      exact_mod_cast (Nat.sub_pos_of_lt this)
    positivity
  change distToSet rect ({0, -1, 1} : Finset ℝ) ^ 2 ≤ 4 * ε /
      ((κ i1 : ℝ) * (κ i2 : ℝ) * (κ r : ℝ) * ((κ r - 1 : ℕ) : ℝ) /
        ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)))
  apply (le_div_iff₀ hprobpos).2
  nlinarith [haggregate, herror]

/-- The same aggregate endpoint bound when the two exceptional colours coincide. This is the
equal-colour case of Filmus's two-exception event. -/
theorem doubleSwap_sameColour_event_dist_bound {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 4) (hpos2 : ∀ x, 2 ≤ κ x)
    (f : Multislice (m + 4) c κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin (m + 4) → Fin c → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin (m + 4),
      ∑ i : Fin c, a j i * coordIndicator j i u)
    (J1 j1 J2 j2 : Fin (m + 4))
    (hJ1j1 : J1 ≠ j1) (hJ2j2 : J2 ≠ j2)
    (hJ1J2 : J1 ≠ J2) (hJ1j2 : J1 ≠ j2)
    (hj1J2 : j1 ≠ J2) (hj1j2 : j1 ≠ j2)
    (i r : Fin c) (hir : i ≠ r) :
    distToSet (a J1 i - a J1 r - a j1 i + a j1 r +
        (a J2 i - a J2 r - a j2 i + a j2 r))
        ({0, -1, 1} : Finset ℝ) ^ 2 ≤
      4 * ε /
        ((κ i : ℝ) * ((κ i - 1 : ℕ) : ℝ) * (κ r : ℝ) *
            ((κ r - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) := by
  let rect : ℝ := a J1 i - a J1 r - a j1 i + a j1 r +
    (a J2 i - a J2 r - a j2 i + a j2 r)
  let err : Multislice (m + 4) c κ → ℝ := fun u =>
    distToSet (f u) ({0, 1} : Finset ℝ) ^ 2
  let event : Multislice (m + 4) c κ → ℝ := fun u =>
    if u.val J1 = i ∧ u.val j1 = r ∧ u.val J2 = i ∧ u.val j2 = r then (1 : ℝ) else 0
  have htrans (u : Multislice (m + 4) c κ) :
      f u - f (transposeCoords J2 j2 (transposeCoords J1 j1 u)) =
        (a J1 (u.val J1) - a J1 (u.val j1) - a j1 (u.val J1) + a j1 (u.val j1)) +
          (a J2 (u.val J2) - a J2 (u.val j2) - a j2 (u.val J2) + a j2 (u.val j2)) := by
    rw [hrepr]
    simp only [sum_coeff_mul_coordIndicator]
    linarith [doubleSwap_coeffEval a u J1 j1 J2 j2 hJ1j1 hJ2j2 hJ1J2 hJ1j2 hj1J2 hj1j2]
  have hpoint (u : Multislice (m + 4) c κ) :
      (1 / 2 : ℝ) * distToSet rect ({0, -1, 1} : Finset ℝ) ^ 2 * event u ≤
        err u + err (transposeCoords J2 j2 (transposeCoords J1 j1 u)) := by
    by_cases hevent : u.val J1 = i ∧ u.val j1 = r ∧ u.val J2 = i ∧ u.val j2 = r
    · dsimp [event]
      rw [ite_eq_left hevent, mul_one]
      have hrect :
          f u - f (transposeCoords J2 j2 (transposeCoords J1 j1 u)) = rect := by
        rw [htrans u]
        simp [rect, hevent.1, hevent.2.1, hevent.2.2.1, hevent.2.2.2]
      have hdist := distToSet_sub_sq_lower_bound (f u)
        (f (transposeCoords J2 j2 (transposeCoords J1 j1 u)))
      rw [hrect] at hdist
      simpa [err] using hdist
    · dsimp [event]
      rw [ite_eq_right hevent, mul_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  have havgSwap :
      Probability.avg (fun u => err (transposeCoords J2 j2 (transposeCoords J1 j1 u))) = Probability.avg err := by
    calc
      Probability.avg (fun u => err (transposeCoords J2 j2 (transposeCoords J1 j1 u))) =
          Probability.avg (fun u => (fun v => err (transposeCoords J2 j2 v))
            (permAction (Equiv.swap J1 j1) u)) := by
              rfl
      _ = Probability.avg (fun v => err (transposeCoords J2 j2 v)) :=
        avg_permAction (Equiv.swap J1 j1) (fun v => err (transposeCoords J2 j2 v))
      _ = Probability.avg err := by
        change Probability.avg (fun v => err (permAction (Equiv.swap J2 j2) v)) = Probability.avg err
        exact avg_permAction (Equiv.swap J2 j2) err
  have haggregate := Probability.avg_le_avg hpoint
  have hprob := fourSameColourEvent_avg hsum hpos2 J1 j1 J2 j2
    hJ1j1 hJ1J2 hJ1j2 hj1J2 hj1j2 hJ2j2 i r hir
  rw [Probability.avg_mul_left, Probability.avg_add, havgSwap, hprob] at haggregate
  have hnonneg : 0 ≤ Probability.avg err := by
    unfold Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
    · positivity
  have hε : 0 ≤ ε := by linarith [herror, hnonneg]
  have hprobpos : 0 <
      (κ i : ℝ) * ((κ i - 1 : ℕ) : ℝ) * (κ r : ℝ) * ((κ r - 1 : ℕ) : ℝ) /
        ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
    have hi := hpos2 i
    have hr := hpos2 r
    have hiR : 0 < (κ i : ℝ) := by exact_mod_cast (show 0 < κ i by omega)
    have him1R : 0 < ((κ i - 1 : ℕ) : ℝ) := by
      have : 1 < κ i := by omega
      exact_mod_cast (Nat.sub_pos_of_lt this)
    have hrR : 0 < (κ r : ℝ) := by exact_mod_cast (show 0 < κ r by omega)
    have hrm1R : 0 < ((κ r - 1 : ℕ) : ℝ) := by
      have : 1 < κ r := by omega
      exact_mod_cast (Nat.sub_pos_of_lt this)
    positivity
  change distToSet rect ({0, -1, 1} : Finset ℝ) ^ 2 ≤ 4 * ε /
      ((κ i : ℝ) * ((κ i - 1 : ℕ) : ℝ) * (κ r : ℝ) *
          ((κ r - 1 : ℕ) : ℝ) /
        ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)))
  apply (le_div_iff₀ hprobpos).2
  nlinarith [haggregate, herror]

/-- Filmus's two-exception contradiction after reference-colour elimination. The event-mass
hypothesis is split explicitly according to whether the two exceptional colours coincide. -/
theorem two_exceptions_pattern_contradiction {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ x : Fin (c + 1), κ x = m + 4) (hpos2 : ∀ x, 2 ≤ κ x)
    (f : Multislice (m + 4) (c + 1) κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin (m + 4) → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin (m + 4),
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (base : Fin c → ℝ) (pattern : Fin (m + 4) → Fin c → Bool)
    (δ : ℝ)
    (hrows : ∀ j i,
      (a j i.castSucc - a j (Fin.last c) - base i -
        (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (hδ : δ ≤ 1 / 256)
    (v : Fin c → Bool) (j1 j2 J1 J2 : Fin (m + 4))
    (hj12 : j1 ≠ j2) (hj1 : pattern j1 = v) (hj2 : pattern j2 = v)
    (hJ1 : pattern J1 ≠ v) (hJ2 : pattern J2 ≠ v)
    (hJ12 : J1 ≠ J2)
    (i1 i2 : Fin c) (hi1 : pattern J1 i1 ≠ v i1)
    (hi2 : pattern J2 i2 ≠ v i2)
    (hsmall : 8 * ε <
      (if i1 = i2 then
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ)
          /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))
       else
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
            ((κ (Fin.last c) - 1 : ℕ) : ℝ)
          /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)))) :
    False := by
  have hJ1j1 : J1 ≠ j1 := by
    intro h
    apply hJ1
    simpa [h] using hj1
  have hJ1j2 : J1 ≠ j2 := by
    intro h
    apply hJ1
    simpa [h] using hj2
  have hJ2j1 : J2 ≠ j1 := by
    intro h
    apply hJ2
    simpa [h] using hj1
  have hJ2j2 : J2 ≠ j2 := by
    intro h
    apply hJ2
    simpa [h] using hj2
  obtain ⟨A1, B1, hpair1, hA1, hB1⟩ := orient_pattern_pair pattern v J1 j1 hj1 i1 hi1
  obtain ⟨A2, B2, hpair2, hA2, hB2⟩ := orient_pattern_pair pattern v J2 j2 hj2 i2 hi2
  have hA1B1 : A1 ≠ B1 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ1j1
    · exact Ne.symm hJ1j1
  have hA2B2 : A2 ≠ B2 := by
    rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ2j2
    · exact Ne.symm hJ2j2
  have hA1A2 : A1 ≠ A2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ12
    · exact hJ1j2
    · exact Ne.symm hJ2j1
    · exact hj12
  have hA1B2 : A1 ≠ B2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hJ1j2
    · exact hJ12
    · exact hj12
    · exact Ne.symm hJ2j1
  have hB1A2 : B1 ≠ A2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Ne.symm hJ2j1
    · exact hj12
    · exact hJ12
    · exact hJ1j2
  have hB1B2 : B1 ≠ B2 := by
    rcases hpair1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hj12
    · exact Ne.symm hJ2j1
    · exact hJ1j2
    · exact hJ12
  let coeff : Fin (m + 4) → Fin c → ℝ := fun j i =>
    a j i.castSucc - a j (Fin.last c)
  have hrows' : ∀ j i,
      (coeff j i - base i - (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ := by
    intro j i
    simpa [coeff] using hrows j i
  have hx : (coeff A1 i1 - coeff B1 i1 - 1) ^ 2 ≤ 4 * δ :=
    coefficient_rectangle_near_one coeff base pattern δ hrows' A1 B1 i1 hA1 hB1
  have hy : (coeff A2 i2 - coeff B2 i2 - 1) ^ 2 ≤ 4 * δ :=
    coefficient_rectangle_near_one coeff base pattern δ hrows' A2 B2 i2 hA2 hB2
  have hlower : (1 / 2 : ℝ) ≤
      distToSet (coeff A1 i1 - coeff B1 i1 + (coeff A2 i2 - coeff B2 i2))
        ({0, -1, 1} : Finset ℝ) ^ 2 :=
    doubleSwap_endpoint hδ hx hy
  by_cases hi : i1 = i2
  · subst i2
    simp at hsmall
    have hupper := doubleSwap_sameColour_event_dist_bound hsum hpos2 f ε herror a0 a hrepr
      A1 B1 A2 B2 hA1B1 hA2B2 hA1A2 hA1B2 hB1A2 hB1B2
      i1.castSucc (Fin.last c) (Fin.castSucc_ne_last i1)
    have hupper' :
        distToSet (coeff A1 i1 - coeff B1 i1 + (coeff A2 i1 - coeff B2 i1))
          ({0, -1, 1} : Finset ℝ) ^ 2 ≤
        4 * ε /
          ((κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
              (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) := by
      convert hupper using 1; dsimp [coeff]; ring_nf
    have hPpos : 0 <
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
      have hi1' := hpos2 i1.castSucc
      have hr' := hpos2 (Fin.last c)
      have hi1sub : 0 < ((κ i1.castSucc - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < κ i1.castSucc))
      have hrsub : 0 < ((κ (Fin.last c) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < κ (Fin.last c)))
      positivity
    have hlt : 4 * ε /
          ((κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
              (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) < (1 / 2 : ℝ) := by
      apply (div_lt_iff₀ hPpos).2
      nlinarith
    linarith [hlower, hupper', hlt]
  · simp [hi] at hsmall
    have hi12 : i1.castSucc ≠ i2.castSucc := by
      simpa using hi
    have hupper := doubleSwap_event_dist_bound hsum hpos2 f ε herror a0 a hrepr
      A1 B1 A2 B2 hA1B1 hA2B2 hA1A2 hA1B2 hB1A2 hB1B2
      i1.castSucc i2.castSucc (Fin.last c)
      (Fin.castSucc_ne_last i1) hi12 (Fin.castSucc_ne_last i2)
    have hupper' :
        distToSet (coeff A1 i1 - coeff B1 i1 + (coeff A2 i2 - coeff B2 i2))
          ({0, -1, 1} : Finset ℝ) ^ 2 ≤
        4 * ε /
          ((κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
              ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) := by
      convert hupper using 1; dsimp [coeff]; ring_nf
    have hPpos : 0 <
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
            ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)) := by
      have hi1' := hpos2 i1.castSucc
      have hi2' := hpos2 i2.castSucc
      have hr' := hpos2 (Fin.last c)
      have hrsub : 0 < ((κ (Fin.last c) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.sub_pos_of_lt (by omega : 1 < κ (Fin.last c)))
      positivity
    have hlt : 4 * ε /
          ((κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
              ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
            ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))) < (1 / 2 : ℝ) := by
      apply (div_lt_iff₀ hPpos).2
      nlinarith
    linarith [hlower, hupper', hlt]

/-- The paper's pattern-concentration conclusion: once the two-exception event is larger than
the error scale for every pair of exceptional colours, a repeated midpoint pattern can fail at
at most one coordinate. -/
theorem coefficient_pattern_all_but_one {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ x : Fin (c + 1), κ x = m + 4) (hpos2 : ∀ x, 2 ≤ κ x)
    (f : Multislice (m + 4) (c + 1) κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin (m + 4) → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin (m + 4),
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (base : Fin c → ℝ) (pattern : Fin (m + 4) → Fin c → Bool)
    (δ : ℝ)
    (hrows : ∀ j i,
      (a j i.castSucc - a j (Fin.last c) - base i -
        (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (hδ : δ ≤ 1 / 256)
    (hv : ∃ v : Fin c → Bool, ∃ j1 j2 : Fin (m + 4), j1 ≠ j2 ∧
      pattern j1 = v ∧ pattern j2 = v)
    (hsmall : ∀ i1 i2 : Fin c, 8 * ε <
      (if i1 = i2 then
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last c) : ℝ) * ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ))
       else
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last c) : ℝ) *
            ((κ (Fin.last c) - 1 : ℕ) : ℝ) /
          ((m + 4 : ℝ) * (m + 3 : ℝ) * (m + 2 : ℝ) * (m + 1 : ℝ)))) :
    ∃ v : Fin c → Bool, ∃ j1 j2 : Fin (m + 4), j1 ≠ j2 ∧
      pattern j1 = v ∧ pattern j2 = v ∧
      ∀ J1 J2, pattern J1 ≠ v → pattern J2 ≠ v → J1 = J2 := by
  classical
  obtain ⟨v, j1, j2, hj12, hj1, hj2⟩ := hv
  have hcolor (J : Fin (m + 4)) (hJ : pattern J ≠ v) :
      ∃ i : Fin c, pattern J i ≠ v i := by
    by_contra hnone
    apply hJ
    funext i
    by_contra hi
    exact hnone ⟨i, hi⟩
  refine ⟨v, j1, j2, hj12, hj1, hj2, ?_⟩
  intro J1 J2 hJ1 hJ2
  by_contra hne
  obtain ⟨i1, hi1⟩ := hcolor J1 hJ1
  obtain ⟨i2, hi2⟩ := hcolor J2 hJ2
  apply two_exceptions_pattern_contradiction hsum hpos2 f ε herror a0 a hrepr
    base pattern δ hrows hδ v j1 j2 J1 J2 hj12 hj1 hj2 hJ1 hJ2 hne i1 i2 hi1 hi2
    (hsmall i1 i2)

set_option maxHeartbeats 1000000 in
/-- `coefficient_pattern_all_but_one` on an `n`-point multislice with `4 ≤ n`, rather than on
`m + 4` points. The proof transports the coefficient sum and the four event coordinates along the
cast of the number of points. -/
theorem coefficient_pattern_all_but_one_general {n d : ℕ}
    {κ : Fin (d + 1) → ℕ}
    (hn4 : 4 ≤ n) (hsum : ∑ x : Fin (d + 1), κ x = n)
    (hpos2 : ∀ x, 2 ≤ κ x)
    (f : Multislice n (d + 1) κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin n → Fin (d + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin n,
      ∑ i : Fin (d + 1), a j i * coordIndicator j i u)
    (base : Fin d → ℝ) (pattern : Fin n → Fin d → Bool)
    (δ : ℝ)
    (hrows : ∀ j i,
      (a j i.castSucc - a j (Fin.last d) - base i -
        (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (hδ : δ ≤ 1 / 256)
    (hv : ∃ v : Fin d → Bool, ∃ j1 j2 : Fin n, j1 ≠ j2 ∧
      pattern j1 = v ∧ pattern j2 = v)
    (hsmall : ∀ i1 i2 : Fin d, 8 * ε <
      (if i1 = i2 then
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
          ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))
       else
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last d) : ℝ) *
            ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
          ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ)))) :
    ∃ v : Fin d → Bool, ∃ j1 j2 : Fin n, j1 ≠ j2 ∧
      pattern j1 = v ∧ pattern j2 = v ∧
      ∀ J1 J2, pattern J1 ≠ v → pattern J2 ≠ v → J1 = J2 := by
  let m := n - 4
  have hdim : m + 4 = n := by
    dsimp [m]
    omega
  have hm3 : m + 3 = n - 1 := by dsimp [m]; omega
  have hm2 : m + 2 = n - 2 := by dsimp [m]; omega
  have hm1 : m + 1 = n - 3 := by dsimp [m]; omega
  let eCast := multisliceCastEquiv (κ := κ) hdim
  let castFin := Fin.castOrderIso hdim
  let fCast : Multislice (m + 4) (d + 1) κ → ℝ := fun u => f (eCast u)
  let aCast : Fin (m + 4) → Fin (d + 1) → ℝ := fun j i => a (castFin j) i
  let patternCast : Fin (m + 4) → Fin d → Bool := fun j i => pattern (castFin j) i
  have hsumCast : ∑ x : Fin (d + 1), κ x = m + 4 := by
    dsimp [m]
    omega
  have herrorCast : Probability.avg (fun u : Multislice (m + 4) (d + 1) κ =>
      distToSet (fCast u) ({0, 1} : Finset ℝ) ^ 2) = ε := by
    have he := Probability.avg_equiv eCast
      (fun u : Multislice n (d + 1) κ =>
        distToSet (f u) ({0, 1} : Finset ℝ) ^ 2)
    simpa only [fCast] using he.trans herror
  have hreprCast : fCast = fun u => a0 + ∑ j : Fin (m + 4),
      ∑ i : Fin (d + 1), aCast j i * coordIndicator j i u := by
    funext u
    change f (eCast u) = _
    rw [hrepr]
    change a0 + ∑ j : Fin n, ∑ i : Fin (d + 1), a j i *
        coordIndicator j i (eCast u) =
      a0 + ∑ j : Fin (m + 4), ∑ i : Fin (d + 1),
        aCast j i * coordIndicator j i u
    have hs := castFin.sum_comp
      (fun j : Fin n => ∑ i : Fin (d + 1), a j i * coordIndicator j i (eCast u))
    have hs' : (∑ j : Fin n, ∑ i : Fin (d + 1), a j i *
        coordIndicator j i (eCast u)) =
        ∑ j : Fin (m + 4), ∑ i : Fin (d + 1),
          aCast j i * coordIndicator j i u := by
      symm
      rw [← hs]
      apply Finset.sum_congr rfl
      intro j hj'
      apply Finset.sum_congr rfl
      intro i hi'
      rfl
    rw [hs']
  have hrowsCast : ∀ j i,
      (aCast j i.castSucc - aCast j (Fin.last d) - base i -
        (if patternCast j i then (1 : ℝ) else 0)) ^ 2 ≤ δ := by
    intro j i
    simpa [aCast, patternCast, castFin] using hrows (castFin j) i
  have hvCast : ∃ v : Fin d → Bool, ∃ j1 j2 : Fin (m + 4), j1 ≠ j2 ∧
      patternCast j1 = v ∧ patternCast j2 = v := by
    rcases hv with ⟨v, j1, j2, hj, hj1, hj2⟩
    refine ⟨v, castFin.symm j1, castFin.symm j2, ?_, ?_, ?_⟩
    · intro h
      apply hj
      exact congrArg castFin h
    · simpa [patternCast] using hj1
    · simpa [patternCast] using hj2
  have hm4R : (m : ℝ) + 4 = (n : ℝ) := by
    exact_mod_cast hdim
  have hm3R : (m : ℝ) + 3 = (n : ℝ) - 1 := by
    have h : (m : ℝ) + 3 = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hm3
    rw [Nat.cast_sub (by omega : 1 ≤ n)] at h
    norm_num at h ⊢
    exact h
  have hm2R : (m : ℝ) + 2 = (n : ℝ) - 2 := by
    have h : (m : ℝ) + 2 = ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hm2
    rw [Nat.cast_sub (by omega : 2 ≤ n)] at h
    norm_num at h ⊢
    exact h
  have hm1R : (m : ℝ) + 1 = (n : ℝ) - 3 := by
    have h : (m : ℝ) + 1 = ((n - 3 : ℕ) : ℝ) := by exact_mod_cast hm1
    rw [Nat.cast_sub (by omega : 3 ≤ n)] at h
    norm_num at h ⊢
    exact h
  have hsmallCast : ∀ i1 i2 : Fin d, 8 * ε <
      (if h : i1 = i2 then
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
          (((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1))
       else
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) * (κ (Fin.last d) : ℝ) *
            ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
          (((m : ℝ) + 4) * ((m : ℝ) + 3) * ((m : ℝ) + 2) * ((m : ℝ) + 1))) := by
    intro i1 i2
    simpa [hm4R, hm3R, hm2R, hm1R] using hsmall i1 i2
  obtain ⟨v, j1, j2, hj, hj1, hj2, hall⟩ :=
    coefficient_pattern_all_but_one hsumCast hpos2 fCast ε herrorCast
      a0 aCast hreprCast base patternCast δ hrowsCast hδ hvCast hsmallCast
  refine ⟨v, castFin j1, castFin j2, ?_, ?_, ?_, ?_⟩
  · intro h
    apply hj
    exact congrArg castFin.symm h
  · simpa [patternCast] using hj1
  · simpa [patternCast] using hj2
  · intro J1 J2 hJ1 hJ2
    have hJ1' : patternCast (castFin.symm J1) ≠ v := by
      simpa [patternCast] using hJ1
    have hJ2' : patternCast (castFin.symm J2) ≠ v := by
      simpa [patternCast] using hJ2
    have h := hall (castFin.symm J1) (castFin.symm J2) hJ1' hJ2'
    exact congrArg castFin h


set_option maxHeartbeats 1000000 in
theorem avg_fixedColor_peel_nested {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m + 1)
    (hpos : ∀ i, 0 < κ i) (p : Fin (m + 1))
    (E : ℝ → ℝ) (F : Multislice (m + 1) (c + 1) κ → ℝ) :
    Probability.avg (fun u => E (F u)) =
      ∑ I : Fin (c + 1), ((κ I : ℝ) / (m + 1 : ℝ)) *
        Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c)
            (inductionReducedWeights κ I) =>
          Probability.avg (peeledRestriction (inductionReducedWeights_sum hsum hpos I)
            A (fun v => E (F (fixedColorExtension p I (hpos I) v))))) := by
  rw [avg_eq_sum_fixedColor_weight hsum hpos p]
  apply Finset.sum_congr rfl
  intro I hI
  rw [avg_peel_restriction (inductionReducedWeights_sum hsum hpos I)
    (fun v : Multislice m (c + 1) (inductionReducedWeights κ I) =>
      E (F (fixedColorExtension p I (hpos I) v)))]

theorem peeledRestriction_isDegreeOne {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)
    (f : Multislice m (c + 1) κ → ℝ) (hf : IsDegreeOne f) :
    IsDegreeOne (peeledRestriction hsum A f) := by
  obtain ⟨c0, a, hfa⟩ := hf
  let eDom := peelDomainEquiv A
  let eCol := lowerColorEquiv c
  let b : Fin (m - κ (Fin.last c)) → Fin c → ℝ := fun x i =>
    a (eDom.symm x).1 (eCol i).1
  let const : ℝ := c0 + ∑ j ∈ A.1, a j (Fin.last c)
  refine ⟨const, b, ?_⟩
  rw [hfa]
  funext w
  dsimp [peeledRestriction, b, const]
  have hmap_val (j : Fin m) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val j =
        extendFun (Fin m) (Fin (c + 1)) (Fin.last c) A.1
          (multisliceToPeelFiber A w).val j := by
    rfl
  have hvalue_mem (j : Fin m) (hj : j ∉ A.1) :
      (multisliceToPeelFiber A w).val ⟨j, hj⟩ =
        (eCol (w.val (eDom ⟨j, hj⟩))).1 := by
    rfl
  have hparent_mem (j : Fin m) (hj : j ∉ A.1) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val j =
        (eCol (w.val (eDom ⟨j, hj⟩))).1 := by
    rw [hmap_val j, extendFun_of_not_mem (Fin m) (Fin (c + 1)) hj]
    exact hvalue_mem j hj
  have hparent_A (j : Fin m) (hj : j ∈ A.1) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val j = Fin.last c := by
    rw [hmap_val j, extendFun_of_mem (Fin m) (Fin (c + 1)) hj]
  have hindicator_mem (j : Fin m) (hj : j ∉ A.1) (i : Fin c) :
      coordIndicator j i.castSucc
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)) =
        coordIndicator (eDom ⟨j, hj⟩) i w := by
    simp only [coordIndicator]
    rw [hparent_mem j hj]
    have heq : (eCol (w.val (eDom ⟨j, hj⟩))).1 = i.castSucc ↔
        w.val (eDom ⟨j, hj⟩) = i := by
      constructor
      · intro h
        apply eCol.injective
        apply Subtype.ext
        exact h
      · intro h
        subst h
        rfl
    by_cases h : w.val (eDom ⟨j, hj⟩) = i
    · simp [h] at heq
      split <;> simp_all
    · have h' : ¬(eCol (w.val (eDom ⟨j, hj⟩))).1 = i.castSucc := by
        intro hi'
        exact h (eCol.injective (Subtype.ext hi'))
      simp [h, h']
  have hindicator_last_mem (j : Fin m) (hj : j ∉ A.1) :
      coordIndicator j (Fin.last c)
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)) = 0 := by
    simp only [coordIndicator]
    rw [hparent_mem j hj]
    exact ite_eq_right (by
      intro hlast
      exact (Finset.mem_erase.mp (eCol (w.val (eDom ⟨j, hj⟩))).property).1 hlast)
  have hindicator_A (j : Fin m) (hj : j ∈ A.1) (i : Fin c) :
      coordIndicator j i.castSucc
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)) = 0 := by
    simp only [coordIndicator]
    rw [hparent_A j hj]
    exact ite_eq_right ((Fin.castSucc_ne_last i).symm)
  have hindicator_last_A (j : Fin m) (hj : j ∈ A.1) :
      coordIndicator j (Fin.last c)
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)) = 1 := by
    simp only [coordIndicator]
    rw [hparent_A j hj]
    simp
  have hinner (j : Fin m) :
      (∑ i : Fin (c + 1), a j i *
        coordIndicator j i (multislicePeelMap hsum A (multisliceToPeelFiber A w))) =
      if hj : j ∈ A.1 then a j (Fin.last c) else
        ∑ i : Fin c, a j i.castSucc * coordIndicator (eDom ⟨j, hj⟩) i w := by
    rw [Fin.sum_univ_castSucc]
    by_cases hj : j ∈ A.1
    · rw [dite_eq_left hj]
      simp_rw [hindicator_A j hj, hindicator_last_A j hj]
      simp
    · rw [dite_eq_right hj]
      simp_rw [hindicator_mem j hj, hindicator_last_mem j hj]
      ring
  have hA_sum :
      (∑ j : Fin m, if j ∈ A.1 then a j (Fin.last c) else 0) =
        ∑ j ∈ A.1, a j (Fin.last c) := by
    rw [← Finset.sum_filter]
    simp
  let qSub : {j : Fin m // j ∉ A.1} → ℝ := fun y =>
    ∑ i : Fin c, a y.1 i.castSucc * coordIndicator (eDom y) i w
  let qLower : Fin (m - κ (Fin.last c)) → ℝ := fun x =>
    ∑ i : Fin c, a (eDom.symm x).1 i.castSucc * coordIndicator x i w
  let qFull : Fin m → ℝ := fun j => if hj : j ∉ A.1 then
    ∑ i : Fin c, a j i.castSucc * coordIndicator (eDom ⟨j, hj⟩) i w else 0
  have hcomp_sum : (∑ j : Fin m, qFull j) =
        ∑ x : Fin (m - κ (Fin.last c)), qLower x := by
    have hfilter :
        (∑ j : Fin m, qFull j) =
          ∑ y : {j : Fin m // j ∉ A.1}, qSub y := by
      calc
        (∑ j : Fin m, qFull j) =
            ∑ j ∈ (Finset.univ.filter (fun j : Fin m => j ∉ A.1)), qFull j := by
              calc
                (∑ j : Fin m, qFull j) =
                    ∑ j : Fin m, if j ∉ A.1 then qFull j else 0 := by
                      apply Finset.sum_congr rfl
                      intro j hj
                      by_cases h : j ∉ A.1 <;> simp [h, qFull]
                _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin m => j ∉ A.1)), qFull j := by
                  exact (Finset.sum_filter (s := (Finset.univ : Finset (Fin m)))
                    (p := fun j : Fin m => j ∉ A.1) qFull).symm
        _ = ∑ y : {j : Fin m // j ∉ A.1}, qSub y := by
          calc
            (∑ j ∈ (Finset.univ.filter (fun j : Fin m => j ∉ A.1)), qFull j) =
                ∑ y : {j : Fin m // j ∉ A.1}, qFull y.1 :=
              Finset.sum_subtype (s := (Finset.univ.filter (fun j : Fin m => j ∉ A.1)))
                (by intro j; simp) qFull
            _ = ∑ y : {j : Fin m // j ∉ A.1}, qSub y := by
              apply Finset.sum_congr rfl
              intro y hy
              dsimp [qFull, qSub]
              simp [y.property]
    rw [hfilter]
    have heq := eDom.sum_comp qLower
    dsimp [qSub, qLower] at heq ⊢
    simp only [eDom.symm_apply_apply] at heq
    exact heq
  symm
  calc
    const + ∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
        b x i * coordIndicator x i w =
      c0 + (∑ j ∈ A.1, a j (Fin.last c)) +
        ∑ x : Fin (m - κ (Fin.last c)), qLower x := by
          dsimp [const, b, qLower]
          have hcolval (i : Fin c) : (eCol i).1 = i.castSucc := by rfl
          simp_rw [hcolval]
    _ = c0 + ∑ j : Fin m, ∑ i : Fin (c + 1), a j i *
        coordIndicator j i (multislicePeelMap hsum A (multisliceToPeelFiber A w)) := by
      have hsplit :
          ∑ j : Fin m, ∑ i : Fin (c + 1), a j i *
              coordIndicator j i (multislicePeelMap hsum A (multisliceToPeelFiber A w)) =
            (∑ j : Fin m, if j ∈ A.1 then a j (Fin.last c) else 0) +
              (∑ j : Fin m, qFull j) := by
        apply Eq.symm
        calc
          (∑ j : Fin m, if j ∈ A.1 then a j (Fin.last c) else 0) +
              (∑ j : Fin m, qFull j) =
              ∑ j : Fin m, ((if j ∈ A.1 then a j (Fin.last c) else 0) + qFull j) := by
                rw [← Finset.sum_add_distrib]
          _ = ∑ j : Fin m, ∑ i : Fin (c + 1), a j i *
              coordIndicator j i (multislicePeelMap hsum A (multisliceToPeelFiber A w)) := by
                apply Finset.sum_congr rfl
                intro j hj
                rw [hinner j]
                by_cases hja : j ∈ A.1
                · simp [hja, qFull]
                · simp [hja, qFull]
      rw [hsplit, hA_sum, hcomp_sum]
      ring

set_option maxHeartbeats 1000000 in
theorem peeledRestriction_referenceFree_formula {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)
    (f : Multislice m (c + 1) κ → ℝ) (a0 : ℝ) (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u) :
    peeledRestriction hsum A f =
      fun w => (a0 + ∑ j : Fin m, a j (Fin.last c)) +
        ∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
          (a ((peelDomainEquiv A).symm x).1 i.castSucc -
            a ((peelDomainEquiv A).symm x).1 (Fin.last c)) * coordIndicator x i w := by
  let eDom := peelDomainEquiv A
  funext w
  change f (multislicePeelMap hsum A (multisliceToPeelFiber A w)) = _
  rw [hrepr]
  dsimp
  have hRF := referenceFree_affine_rewrite a0 a
    (multislicePeelMap hsum A (multisliceToPeelFiber A w))
  rw [hRF]
  let d : Fin m → Fin c → ℝ := fun j i =>
    a j i.castSucc - a j (Fin.last c)
  have hmap_val (j : Fin m) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val j =
        extendFun (Fin m) (Fin (c + 1)) (Fin.last c) A.1
          (multisliceToPeelFiber A w).val j := by
    rfl
  have hvalue_mem (j : Fin m) (hj : j ∉ A.1) :
      (multisliceToPeelFiber A w).val ⟨j, hj⟩ =
        (lowerColorEquiv c (w.val (eDom ⟨j, hj⟩))).1 := by
    rfl
  have hparent_mem (j : Fin m) (hj : j ∉ A.1) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val j =
        (lowerColorEquiv c (w.val (eDom ⟨j, hj⟩))).1 := by
    rw [hmap_val j, extendFun_of_not_mem (Fin m) (Fin (c + 1)) hj]
    exact hvalue_mem j hj
  have hparent_A (j : Fin m) (hj : j ∈ A.1) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val j = Fin.last c := by
    rw [hmap_val j, extendFun_of_mem (Fin m) (Fin (c + 1)) hj]
  have hindicator_mem (j : Fin m) (hj : j ∉ A.1) (i : Fin c) :
      coordIndicator j i.castSucc
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)) =
        coordIndicator (eDom ⟨j, hj⟩) i w := by
    simp only [coordIndicator]
    rw [hparent_mem j hj]
    have heq : (lowerColorEquiv c (w.val (eDom ⟨j, hj⟩))).1 = i.castSucc ↔
        w.val (eDom ⟨j, hj⟩) = i := by
      constructor
      · intro h
        apply (lowerColorEquiv c).injective
        apply Subtype.ext
        exact h
      · intro h
        subst h
        rfl
    by_cases h : w.val (eDom ⟨j, hj⟩) = i
    · simp [h] at heq
      split <;> simp_all
    · have h' : ¬(lowerColorEquiv c (w.val (eDom ⟨j, hj⟩))).1 = i.castSucc := by
        intro hi'
        exact h ((lowerColorEquiv c).injective (Subtype.ext hi'))
      simp [h, h']
  have hindicator_A (j : Fin m) (hj : j ∈ A.1) (i : Fin c) :
      coordIndicator j i.castSucc
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)) = 0 := by
    simp only [coordIndicator]
    rw [hparent_A j hj]
    exact ite_eq_right ((Fin.castSucc_ne_last i).symm)
  have hsplit :
      (∑ j : Fin m, ∑ i : Fin c, d j i *
        coordIndicator j i.castSucc
          (multislicePeelMap hsum A (multisliceToPeelFiber A w))) =
      ∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
        d (eDom.symm x).1 i * coordIndicator x i w := by
    let qSub : {j : Fin m // j ∉ A.1} → ℝ := fun y =>
      ∑ i : Fin c, d y.1 i * coordIndicator (eDom y) i w
    let qLower : Fin (m - κ (Fin.last c)) → ℝ := fun x =>
      ∑ i : Fin c, d (eDom.symm x).1 i * coordIndicator x i w
    have hfilter :
        (∑ j : Fin m, ∑ i : Fin c, d j i *
          coordIndicator j i.castSucc
            (multislicePeelMap hsum A (multisliceToPeelFiber A w))) =
          ∑ y : {j : Fin m // j ∉ A.1}, qSub y := by
      calc
        _ = ∑ j : Fin m, if j ∉ A.1 then
            ∑ i : Fin c, d j i *
              coordIndicator j i.castSucc
                (multislicePeelMap hsum A (multisliceToPeelFiber A w)) else 0 := by
          apply Finset.sum_congr rfl
          intro j hj
          by_cases h : j ∉ A.1
          · simp [h]
          · have hmem : j ∈ A.1 := by simpa using h
            have hz : ∀ i : Fin c,
                coordIndicator j i.castSucc
                  (multislicePeelMap hsum A (multisliceToPeelFiber A w)) = 0 :=
              fun i => hindicator_A j hmem i
            simp [h, hz]
        _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin m => j ∉ A.1)),
            (∑ i : Fin c, d j i *
              coordIndicator j i.castSucc
                (multislicePeelMap hsum A (multisliceToPeelFiber A w))) := by
          rw [Finset.sum_filter]
        _ = ∑ y : {j : Fin m // j ∉ A.1}, qSub y := by
          calc
            _ = ∑ y : {j : Fin m // j ∉ A.1},
                (∑ i : Fin c, d y.1 i *
                  coordIndicator y.1 i.castSucc
                    (multislicePeelMap hsum A (multisliceToPeelFiber A w))) := by
              exact Finset.sum_subtype (s :=
                (Finset.univ.filter (fun j : Fin m => j ∉ A.1)))
                (by intro j; simp) (fun j => ∑ i : Fin c, d j i *
                  coordIndicator j i.castSucc
                    (multislicePeelMap hsum A (multisliceToPeelFiber A w)))
            _ = ∑ y : {j : Fin m // j ∉ A.1}, qSub y := by
              apply Finset.sum_congr rfl
              intro y hy
              dsimp [qSub]
              simp_rw [hindicator_mem y.1 y.property]
    rw [hfilter]
    have heq := eDom.sum_comp qLower
    dsimp [qSub, qLower] at heq ⊢
    simp only [eDom.symm_apply_apply] at heq
    exact heq
  rw [show (∑ j : Fin m, ∑ i : Fin c, d j i *
      coordIndicator j i.castSucc
        (multislicePeelMap hsum A (multisliceToPeelFiber A w))) =
      ∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
        d (eDom.symm x).1 i * coordIndicator x i w by exact hsplit]


set_option maxHeartbeats 1000000 in
/-- The binary weight vector `(n - k, k)`. -/
def peelBinaryWeights {n k : ℕ} : Fin 2 → ℕ := fun i => if i = 0 then n - k else k

/-- The `k`-subsets of `Fin n` are in bijection with the binary multislice of weights
`(n - k, k)`, a set corresponding to its indicator. -/
def peelBinaryEquiv {n k : ℕ} :
    {A : Finset (Fin n) // A ∈ (Finset.univ : Finset (Fin n)).powersetCard k} ≃
      Multislice n 2 (peelBinaryWeights (n := n) (k := k)) where
  toFun A :=
    ⟨fun j => if j ∈ A.1 then 1 else 0, by
      intro i
      have hA := (Finset.mem_powersetCard.mp A.2).2
      fin_cases i
      · have hfilter :
          (Finset.univ.filter (fun j : Fin n => (if j ∈ A.1 then (1 : Fin 2) else 0) = 0)) =
            (Finset.univ \ A.1) := by
          ext j
          by_cases h : j ∈ A.1 <;> simp [h]
        change (Finset.univ.filter (fun j : Fin n =>
          (if j ∈ A.1 then (1 : Fin 2) else 0) = 0)).card = n - k
        rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ A.1)]
        simp [hA]
      · have hfilter :
          (Finset.univ.filter (fun j : Fin n => (if j ∈ A.1 then (1 : Fin 2) else 0) = 1)) =
            A.1 := by
          ext j
          by_cases h : j ∈ A.1 <;> simp [h]
        change (Finset.univ.filter (fun j : Fin n =>
          (if j ∈ A.1 then (1 : Fin 2) else 0) = 1)).card = k
        rw [hfilter]
        simp [hA]⟩
  invFun u :=
    ⟨Finset.univ.filter (fun j => u.val j = 1), by
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      simpa [peelBinaryWeights] using u.property 1⟩
  left_inv A := by
    apply Subtype.ext
    ext j
    by_cases h : j ∈ A.1
    · simp [h]
    · have hzero : ¬(if j ∈ A.1 then (1 : Fin 2) else 0) = 1 := by simp [h]
      simp [h]
  right_inv u := by
    apply Subtype.ext
    funext j
    by_cases h : u.val j = 1
    · simp [h]
    · have hzero : u.val j = 0 := by omega
      simp [hzero]

/-- The possible last-colour sets of a `(c + 1)`-colour multislice, identified with the binary
multislice of weights `(m - κ (last c), κ (last c))`. -/
def peelSetBinaryEquivOfWeights {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m) :
    peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ ≃
      Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) := by
  have hle : κ (Fin.last c) ≤ m := by
    have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (c + 1))))
      (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last c))
    omega
  exact peelBinaryEquiv


theorem avg_affine_multislice {n c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i : Fin c, κ i = n) (hn : 0 < n)
    (c0 : ℝ) (b : Fin n → Fin c → ℝ) :
    Probability.avg (fun u : Multislice n c κ =>
      c0 + ∑ j : Fin n, ∑ i : Fin c, b j i * coordIndicator j i u) =
      c0 + ∑ j : Fin n, ∑ i : Fin c,
        b j i * ((κ i : ℝ) / (n : ℝ)) := by
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hcoord (j : Fin n) (i : Fin c) :
      Probability.avg (fun u : Multislice n c κ => coordIndicator j i u) =
        (κ i : ℝ) / (n : ℝ) := by
    exact coordColourEvent_avg hsum hn j i
  rw [Probability.avg_add]
  rw [Probability.avg_sum_comm]
  simp_rw [Probability.avg_sum_comm, Probability.avg_mul_left, hcoord]
  rw [Probability.avg_const]

set_option maxHeartbeats 1000000 in
theorem peeledRestriction_mean_formula {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)
    (f : Multislice m (c + 1) κ → ℝ) (a0 : ℝ) (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (hm : 0 < m - κ (Fin.last c)) :
    Probability.avg (peeledRestriction hsum A f) =
      (a0 + ∑ j : Fin m, a j (Fin.last c)) +
        ∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
          (a ((peelDomainEquiv A).symm x).1 i.castSucc -
            a ((peelDomainEquiv A).symm x).1 (Fin.last c)) *
              ((κ i.castSucc : ℝ) / (m - κ (Fin.last c) : ℝ)) := by
  rw [peeledRestriction_referenceFree_formula hsum A f a0 a hrepr]
  have hle : κ (Fin.last c) ≤ m := by
    have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (c + 1))))
      (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last c))
    omega
  have hcast : ((m - κ (Fin.last c) : ℕ) : ℝ) =
      (m : ℝ) - (κ (Fin.last c) : ℝ) := by
    exact Nat.cast_sub hle
  convert (avg_affine_multislice (lowerColorWeights_sum hsum) hm
      (a0 + ∑ j : Fin m, a j (Fin.last c))
      (fun x i => a ((peelDomainEquiv A).symm x).1 i.castSucc -
        a ((peelDomainEquiv A).symm x).1 (Fin.last c))) using 1;
    simp [lowerColorWeights, hcast]

/-- The conditional mean of `f` given that the last-colour set is `A`: the average of
`peeledRestriction hsum A f`. -/
def peeledMean {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (ι := Fin m) (α := Fin (c + 1)) (a := Fin.last c) κ)
    (f : Multislice m (c + 1) κ → ℝ) : ℝ :=
  Probability.avg (peeledRestriction hsum A f)

set_option maxHeartbeats 1000000 in
theorem peeledMean_binary_isDegreeOne {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (hm : 0 < m - κ (Fin.last c))
    (f : Multislice m (c + 1) κ → ℝ) (a0 : ℝ) (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u) :
    IsDegreeOne (fun u : Multislice m 2
        (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
      peeledMean hsum ((peelSetBinaryEquivOfWeights hsum).symm u) f) := by
  let eSet := peelSetBinaryEquivOfWeights hsum
  let r : ℝ := (m - κ (Fin.last c) : ℝ)
  let d : Fin m → Fin c → ℝ := fun j i =>
    a j i.castSucc - a j (Fin.last c)
  let t : Fin m → ℝ := fun j =>
    ∑ i : Fin c, d j i * ((κ i.castSucc : ℝ) / r)
  let C : ℝ := a0 + ∑ j : Fin m, a j (Fin.last c) + ∑ j : Fin m, t j
  refine ⟨C, (fun j i => if i = 1 then -t j else 0), ?_⟩
  funext u
  let A := eSet.symm u
  have hAmean : peeledMean hsum A f =
      (a0 + ∑ j : Fin m, a j (Fin.last c)) +
        ∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
          d ((peelDomainEquiv A).symm x).1 i *
            ((κ i.castSucc : ℝ) / r) := by
    dsimp [peeledMean, d, r]
    exact peeledRestriction_mean_formula hsum A f a0 a hrepr hm
  have hcomp :
      (∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
        d ((peelDomainEquiv A).symm x).1 i *
          ((κ i.castSucc : ℝ) / r)) =
        ∑ y : {j : Fin m // j ∉ A.1}, t y.1 := by
    let eDom := peelDomainEquiv A
    let q : {j : Fin m // j ∉ A.1} → ℝ := fun y => t y.1
    have heq := eDom.symm.sum_comp q
    dsimp [q, t] at heq ⊢
    rw [← heq]
  have hfilter : (∑ y : {j : Fin m // j ∉ A.1}, t y.1) =
      ∑ j : Fin m, if j ∉ A.1 then t j else 0 := by
    calc
      _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin m => j ∉ A.1)), t j := by
        exact (Finset.sum_subtype (s :=
          (Finset.univ.filter (fun j : Fin m => j ∉ A.1)))
          (by intro j; simp) t).symm
      _ = _ := by rw [Finset.sum_filter]
  have htotal : (∑ j : Fin m, if j ∉ A.1 then t j else 0) =
      ∑ j : Fin m, t j - ∑ j ∈ A.1, t j := by
    have hfilter' : (Finset.univ.filter (fun j : Fin m => j ∉ A.1)) =
        (Finset.univ : Finset (Fin m)) \ A.1 := by
      ext j
      simp
    have hsplit := Finset.sum_sdiff (s₁ := A.1)
      (s₂ := (Finset.univ : Finset (Fin m))) (f := t) (Finset.subset_univ A.1)
    rw [← Finset.sum_filter, hfilter']
    have hsumall : ∑ j : Fin m, t j = ∑ j ∈ (Finset.univ : Finset (Fin m)), t j := by simp
    rw [← hsumall]
    linarith
  have hAformula : peeledMean hsum A f = C - ∑ j ∈ A.1, t j := by
    rw [hAmean, hcomp, hfilter, htotal]
    dsimp [C]
    ring
  rw [hAformula]
  have hindicator : ∀ j : Fin m,
      coordIndicator j 1 u = if j ∈ A.1 then (1 : ℝ) else 0 := by
    intro j
    change (if u.val j = 1 then (1 : ℝ) else 0) = _
    have hAdef : A.1 = Finset.univ.filter (fun q : Fin m => u.val q = 1) := by
      dsimp [A, eSet, peelSetBinaryEquivOfWeights, peelBinaryEquiv]
    rw [hAdef]
    by_cases h : u.val j = 1 <;> simp [h]
  dsimp [C]
  simp_rw [Fin.sum_univ_two]
  simp [hindicator]
  ring

/-- The coefficient of coordinate `j` in the conditional mean `peeledMean`: the average, under the
weights `κ i / (m - κ (last c))` of the first `c` colours, of `a j i - a j (last c)`. Together
with `peeledMeanConstant` it gives the explicit formula for the conditional mean, so that the
influence bound can use the coefficient values and not only `IsDegreeOne`. -/
def peeledMeanCoefficient {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (a : Fin m → Fin (c + 1) → ℝ) (j : Fin m) : ℝ :=
  ∑ i : Fin c,
    (a j i.castSucc - a j (Fin.last c)) *
      ((κ i.castSucc : ℝ) / (m - κ (Fin.last c) : ℝ))

/-- The constant term in the explicit formula for the conditional mean `peeledMean`. -/
def peeledMeanConstant {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (a0 : ℝ) (a : Fin m → Fin (c + 1) → ℝ) : ℝ :=
  a0 + ∑ j : Fin m, a j (Fin.last c) +
    ∑ j : Fin m, peeledMeanCoefficient (κ := κ) a j

set_option maxHeartbeats 1000000 in
theorem peeledMean_explicit_formula {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (hm : 0 < m - κ (Fin.last c))
    (f : Multislice m (c + 1) κ → ℝ) (a0 : ℝ)
    (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u) :
    ∀ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
      peeledMean hsum A f = peeledMeanConstant (κ := κ) a0 a -
        ∑ j ∈ A.1, peeledMeanCoefficient (κ := κ) a j := by
  intro A
  let t : Fin m → ℝ := peeledMeanCoefficient (κ := κ) a
  let C : ℝ := peeledMeanConstant (κ := κ) a0 a
  have hAmean : peeledMean hsum A f =
      (a0 + ∑ j : Fin m, a j (Fin.last c)) +
        ∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
          (a ((peelDomainEquiv A).symm x).1 i.castSucc -
            a ((peelDomainEquiv A).symm x).1 (Fin.last c)) *
              ((κ i.castSucc : ℝ) / (m - κ (Fin.last c) : ℝ)) := by
    dsimp [peeledMean]
    exact peeledRestriction_mean_formula hsum A f a0 a hrepr hm
  have hcomp :
      (∑ x : Fin (m - κ (Fin.last c)), ∑ i : Fin c,
        (a ((peelDomainEquiv A).symm x).1 i.castSucc -
          a ((peelDomainEquiv A).symm x).1 (Fin.last c)) *
          ((κ i.castSucc : ℝ) / (m - κ (Fin.last c) : ℝ))) =
        ∑ y : {j : Fin m // j ∉ A.1}, t y.1 := by
    let eDom := peelDomainEquiv A
    have heq := eDom.symm.sum_comp (fun y : {j : Fin m // j ∉ A.1} => t y.1)
    dsimp [t, peeledMeanCoefficient] at heq ⊢
    rw [← heq]
  have hfilter : (∑ y : {j : Fin m // j ∉ A.1}, t y.1) =
      ∑ j : Fin m, if j ∉ A.1 then t j else 0 := by
    calc
      _ = ∑ j ∈ (Finset.univ.filter (fun j : Fin m => j ∉ A.1)), t j := by
        exact (Finset.sum_subtype (s :=
          (Finset.univ.filter (fun j : Fin m => j ∉ A.1)))
          (by intro j; simp) t).symm
      _ = _ := by rw [Finset.sum_filter]
  have htotal : (∑ j : Fin m, if j ∉ A.1 then t j else 0) =
      ∑ j : Fin m, t j - ∑ j ∈ A.1, t j := by
    have hfilter' : (Finset.univ.filter (fun j : Fin m => j ∉ A.1)) =
        (Finset.univ : Finset (Fin m)) \ A.1 := by
      ext j
      simp
    have hsplit := Finset.sum_sdiff (s₁ := A.1)
      (s₂ := (Finset.univ : Finset (Fin m))) (f := t) (Finset.subset_univ A.1)
    rw [← Finset.sum_filter, hfilter']
    have hsumall : ∑ j : Fin m, t j =
        ∑ j ∈ (Finset.univ : Finset (Fin m)), t j := by simp
    rw [← hsumall]
    linarith
  have hAformula : peeledMean hsum A f = C - ∑ j ∈ A.1, t j := by
    rw [hAmean, hcomp, hfilter, htotal]
    dsimp [C, peeledMeanConstant]
    ring
  simpa [t, C] using hAformula

set_option maxHeartbeats 1000000 in
/-- The coefficient-isolation estimate used by the binary constant-piece criterion. If every
row of coefficients has the same rounded pattern `v`, up to squared error `δ`, then every binary
transposition influence of the conditional mean, viewed as a function of the last-colour set, is
at most `4 * δ`. -/
theorem peeledMean_pairInfluence_le {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (hm : 0 < m - κ (Fin.last c))
    (F : Multislice m (c + 1) κ → ℝ) (a0 : ℝ)
    (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : F = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (base : Fin c → ℝ) (pattern : Fin m → Fin c → Bool)
    (δ : ℝ) (hδ : 0 ≤ δ) (v : Fin c → Bool)
    (hrows : ∀ j i,
      (a j i.castSucc - a j (Fin.last c) - base i -
        (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (hpattern : ∀ j, pattern j = v) :
    ∀ x y : Fin m, pairInfluence x y
      (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
        peeledMean hsum ((peelSetBinaryEquivOfWeights hsum).symm u) F) ≤ 4 * δ := by
  classical
  have hle : κ (Fin.last c) ≤ m := by
    have hsingle := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (c + 1))))
      (f := κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last c))
    omega
  have hdenpos : 0 < (m : ℝ) - (κ (Fin.last c) : ℝ) := by
    rw [← Nat.cast_sub hle]
    exact_mod_cast hm
  have hden : ∑ i : Fin c, (κ i.castSucc : ℝ) =
      (m : ℝ) - (κ (Fin.last c) : ℝ) := by
    have hnat := lowerColorWeights_sum hsum
    have hcast := congrArg (fun z : ℕ => (z : ℝ)) hnat
    calc
      _ = ((m - κ (Fin.last c) : ℕ) : ℝ) := by
        simpa [lowerColorWeights] using hcast
      _ = _ := by rw [Nat.cast_sub hle]
  have hw_nonneg (i : Fin c) :
      0 ≤ (κ i.castSucc : ℝ) / (m - κ (Fin.last c) : ℝ) := by
    positivity
  have hw_sum : ∑ i : Fin c,
      (κ i.castSucc : ℝ) / (m - κ (Fin.last c) : ℝ) = 1 := by
    rw [← Finset.sum_div, hden, div_self (ne_of_gt hdenpos)]
  have hrowdiff (x y : Fin m) (i : Fin c) :
      ((a x i.castSucc - a x (Fin.last c)) -
        (a y i.castSucc - a y (Fin.last c))) ^ 2 ≤ 4 * δ := by
    have hx := hrows x i
    have hy := hrows y i
    simp [hpattern x, hpattern y] at hx hy
    nlinarith [sq_nonneg (
      (a x i.castSucc - a x (Fin.last c) - base i -
          (if v i then (1 : ℝ) else 0)) +
        (a y i.castSucc - a y (Fin.last c) - base i -
          (if v i then (1 : ℝ) else 0)))]
  have htdiff (x y : Fin m) :
      (peeledMeanCoefficient (κ := κ) a x -
        peeledMeanCoefficient (κ := κ) a y) ^ 2 ≤ 4 * δ := by
    let r : Fin c → ℝ := fun i =>
      ((a x i.castSucc - a x (Fin.last c)) -
        (a y i.castSucc - a y (Fin.last c)))
    let w : Fin c → ℝ := fun i =>
      (κ i.castSucc : ℝ) / (m - κ (Fin.last c) : ℝ)
    let g : Fin c → ℝ := fun i => (4 * δ) * w i
    have hineq : (∑ i : Fin c, r i * w i) ^ 2 ≤
        (∑ i : Fin c, w i) * ∑ i : Fin c, g i := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · intro i hi
        exact hw_nonneg i
      · intro i hi
        exact mul_nonneg (mul_nonneg (by norm_num) hδ) (hw_nonneg i)
      · intro i hi
        have hri := hrowdiff x y i
        dsimp [r, g]
        calc
          (r i * w i) ^ 2 = r i ^ 2 * w i ^ 2 := by ring
          _ ≤ (4 * δ) * w i ^ 2 :=
            mul_le_mul_of_nonneg_right hri (sq_nonneg (w i))
          _ = w i * ((4 * δ) * w i) := by ring
    have hineq' : (∑ i : Fin c, r i * w i) ^ 2 ≤ 4 * δ := by
      calc
        _ ≤ (∑ i : Fin c, w i) * ∑ i : Fin c, g i := hineq
        _ = (∑ i : Fin c, w i) * (4 * δ * (∑ i : Fin c, w i)) := by
          rw [← Finset.mul_sum]
        _ = 4 * δ := by rw [hw_sum]; ring
    dsimp [r, w] at hineq'
    dsimp [peeledMeanCoefficient]
    rw [← Finset.sum_sub_distrib]
    simpa [sub_mul] using hineq'
  have hsumB : ∑ i : Fin 2,
      peelBinaryWeights (n := m) (k := κ (Fin.last c)) i = m := by
    simp [peelBinaryWeights]
    omega
  let : Nonempty (Multislice m 2
      (peelBinaryWeights (n := m) (k := κ (Fin.last c)))) :=
    Multislice.nonempty hsumB
  intro x y
  let eSet := peelSetBinaryEquivOfWeights hsum
  let μ : Multislice m 2
      (peelBinaryWeights (n := m) (k := κ (Fin.last c))) → ℝ := fun u =>
    peeledMean hsum (eSet.symm u) F
  change pairInfluence x y μ ≤ 4 * δ
  by_cases hxy : x = y
  · subst y
    rw [pairInfluence_self]
    exact mul_nonneg (by norm_num) hδ
  · let t : Fin m → ℝ := peeledMeanCoefficient (κ := κ) a
    let C : ℝ := peeledMeanConstant (κ := κ) a0 a
    have hμformula (u : Multislice m 2
        (peelBinaryWeights (n := m) (k := κ (Fin.last c)))) :
        μ u = C - ∑ j : Fin m, t j * coordIndicator j 1 u := by
      let A := eSet.symm u
      have hA := peeledMean_explicit_formula hsum hm F a0 a hrepr A
      have hindicator : ∀ j : Fin m,
          coordIndicator j 1 u = if j ∈ A.1 then (1 : ℝ) else 0 := by
        intro j
        change (if u.val j = 1 then (1 : ℝ) else 0) = _
        have hAdef : A.1 = Finset.univ.filter (fun q : Fin m => u.val q = 1) := by
          dsimp [A, eSet, peelSetBinaryEquivOfWeights, peelBinaryEquiv]
        rw [hAdef]
        by_cases h : u.val j = 1 <;> simp [h]
      have hsumA :
          (∑ j : Fin m, t j * coordIndicator j 1 u) = ∑ j ∈ A.1, t j := by
        calc
          _ = ∑ j : Fin m, if j ∈ A.1 then t j else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            rw [hindicator j]
            by_cases h : j ∈ A.1 <;> simp [h]
          _ = _ := by
            rw [← Finset.sum_filter]
            simp
      calc
        μ u = peeledMean hsum A F := rfl
        _ = peeledMeanConstant (κ := κ) a0 a -
            ∑ j ∈ A.1, peeledMeanCoefficient (κ := κ) a j := hA
        _ = C - ∑ j : Fin m, t j * coordIndicator j 1 u := by
          rw [← hsumA]
    let b : Fin m → Fin 2 → ℝ := fun j i => if i = 1 then t j else 0
    have hbeval (v0 : Multislice m 2
        (peelBinaryWeights (n := m) (k := κ (Fin.last c)))) :
        (∑ j : Fin m, t j * coordIndicator j 1 v0) =
          ∑ j : Fin m, b j (v0.val j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjEval := sum_coeff_mul_coordIndicator (κ :=
        peelBinaryWeights (n := m) (k := κ (Fin.last c)))
        (fun i => b j i) j v0
      rw [← hjEval]
      simp [b]
    have hSdiff (u : Multislice m 2
        (peelBinaryWeights (n := m) (k := κ (Fin.last c)))) :
        (∑ j : Fin m, t j * coordIndicator j 1 u) -
            ∑ j : Fin m, t j * coordIndicator j 1 (transposeCoords x y u) =
          t x * coordIndicator x 1 u - t x * coordIndicator y 1 u -
            t y * coordIndicator x 1 u + t y * coordIndicator y 1 u := by
      have hb := coeffEval_sub_transpose b u hxy
      rw [← hbeval u, ← hbeval (transposeCoords x y u)] at hb
      simpa [b, coordIndicator] using hb
    have hpoint (u : Multislice m 2
        (peelBinaryWeights (n := m) (k := κ (Fin.last c)))) :
        (μ u - μ (transposeCoords x y u)) ^ 2 ≤
          (t x - t y) ^ 2 := by
      have hux : u.val x = 0 ∨ u.val x = 1 := by omega
      have huy : u.val y = 0 ∨ u.val y = 1 := by omega
      have hdiff : μ u - μ (transposeCoords x y u) =
          - ((∑ j : Fin m, t j * coordIndicator j 1 u) -
            ∑ j : Fin m, t j * coordIndicator j 1 (transposeCoords x y u)) := by
        rw [hμformula u, hμformula (transposeCoords x y u)]
        ring
      have hμdiff : μ u - μ (transposeCoords x y u) =
          - (t x * coordIndicator x 1 u - t x * coordIndicator y 1 u -
            t y * coordIndicator x 1 u + t y * coordIndicator y 1 u) := by
        calc
          _ = - ((∑ j : Fin m, t j * coordIndicator j 1 u) -
              ∑ j : Fin m, t j * coordIndicator j 1 (transposeCoords x y u)) := hdiff
          _ = _ := congrArg Neg.neg (hSdiff u)
      rw [hμdiff]
      rcases hux with hux | hux <;> rcases huy with huy | huy
      · simp [coordIndicator, hux, huy]
        exact sq_nonneg _
      · simp [coordIndicator, hux, huy]
        nlinarith
      · simp [coordIndicator, hux, huy]
        nlinarith
      · simp [coordIndicator, hux, huy]
        exact sq_nonneg _
    have havg := Probability.avg_le_avg hpoint
    rw [Probability.avg_const] at havg
    exact havg.trans (by simpa [t] using htdiff x y)

theorem multislicePeelMap_transpose {m c : ℕ} {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (x y : Fin (m - κ (Fin.last c))) (hxy : x ≠ y)
    (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
    multislicePeelMap hsum A (multisliceToPeelFiber A
      (transposeCoords x y w)) =
      transposeCoords ((peelDomainEquiv A).symm x) ((peelDomainEquiv A).symm y)
        (multislicePeelMap hsum A (multisliceToPeelFiber A w)) := by
  apply Subtype.ext
  funext z
  let eDom := peelDomainEquiv A
  let jx : Fin m := (eDom.symm x).1
  let jy : Fin m := (eDom.symm y).1
  have hjxA : jx ∉ A.1 := (eDom.symm x).property
  have hjyA : jy ∉ A.1 := (eDom.symm y).property
  have hxeqA : eDom ⟨jx, hjxA⟩ = x := by
      simp [jx]
  have hyeqA : eDom ⟨jy, hjyA⟩ = y := by
      simp [jy]
  have hparentXY : (eDom.symm x).1 ≠ (eDom.symm y).1 := by
    intro h
    apply hxy
    simpa using congrArg eDom (Subtype.ext h)
  have hjxy : jx ≠ jy := by
    intro h
    apply hxy
    apply eDom.symm.injective
    apply Subtype.ext
    exact h
  have hparent (w0 : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ))
      (z0 : Fin m) (hz0 : z0 ∉ A.1) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w0)).val z0 =
        (lowerColorEquiv c (w0.val (eDom ⟨z0, hz0⟩))).1 := by
    change extendFun (Fin m) (Fin (c + 1)) (Fin.last c) A.1
        (multisliceToPeelFiber A w0).val z0 = _
    rw [extendFun_of_not_mem (Fin m) (Fin (c + 1)) hz0]
    rfl
  by_cases hz : z ∈ A.1
  · change extendFun (Fin m) (Fin (c + 1)) (Fin.last c) A.1
      (multisliceToPeelFiber A (transposeCoords x y w)).val z =
      (transposeCoords ((peelDomainEquiv A).symm x) ((peelDomainEquiv A).symm y)
        (multislicePeelMap hsum A (multisliceToPeelFiber A w))).val z
    rw [extendFun_of_mem (Fin m) (Fin (c + 1)) hz]
    have hzxA : z ≠ jx := by
      intro h
      exact hjxA (h ▸ hz)
    have hzyA : z ≠ jy := by
      intro h
      exact hjyA (h ▸ hz)
    have hzxExact : z ≠ (eDom.symm x).1 := by simpa [jx] using hzxA
    have hzyExact : z ≠ (eDom.symm y).1 := by simpa [jy] using hzyA
    have hrightA :
        (transposeCoords ((peelDomainEquiv A).symm x) ((peelDomainEquiv A).symm y)
          (multislicePeelMap hsum A (multisliceToPeelFiber A w))).val z = Fin.last c := by
      have hparentA :
          (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val z = Fin.last c := by
        change extendFun (Fin m) (Fin (c + 1)) (Fin.last c) A.1
            (multisliceToPeelFiber A w).val z = _
        rw [extendFun_of_mem (Fin m) (Fin (c + 1)) hz]
      have hswapA :
          (transposeCoords ((peelDomainEquiv A).symm x) ((peelDomainEquiv A).symm y)
            (multislicePeelMap hsum A (multisliceToPeelFiber A w))).val z =
            (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val z := by
        have hswap :
            (Equiv.swap ((eDom.symm x).1) ((eDom.symm y).1)) z = z :=
          Equiv.swap_apply_of_ne_of_ne hzxExact hzyExact
        simpa [transposeCoords, permAction] using congrArg
          (fun q => (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val q) hswap
      rw [hswapA, hparentA]
    exact hrightA.symm
  · by_cases hzx : z = jx
    · subst z
      rw [hparent (transposeCoords x y w) jx hz]
      rw [hxeqA]
      have hleft :
          (lowerColorEquiv c ((transposeCoords x y w).val x)).1 =
            (lowerColorEquiv c (w.val y)).1 := by
        simp [transposeCoords, permAction]
      rw [hleft]
      have hright :
          (transposeCoords ((peelDomainEquiv A).symm x) ((peelDomainEquiv A).symm y)
            (multislicePeelMap hsum A (multisliceToPeelFiber A w))).val jx =
            (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val jy := by
        have hswap :
            (Equiv.swap ((eDom.symm x).1) ((eDom.symm y).1)) jx = jy := by
          simp [jx, jy]
        simpa [transposeCoords, permAction] using congrArg
          (fun q => (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val q) hswap
      rw [hright, hparent w jy hjyA, hyeqA]
    · by_cases hzy : z = jy
      · subst z
        rw [hparent (transposeCoords x y w) jy hz]
        rw [hyeqA]
        have hleft :
            (lowerColorEquiv c ((transposeCoords x y w).val y)).1 =
              (lowerColorEquiv c (w.val x)).1 := by
          simp [transposeCoords, permAction]
        rw [hleft]
        have hright :
            (transposeCoords ((peelDomainEquiv A).symm x) ((peelDomainEquiv A).symm y)
              (multislicePeelMap hsum A (multisliceToPeelFiber A w))).val jy =
              (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val jx := by
          have hswap :
              (Equiv.swap ((eDom.symm x).1) ((eDom.symm y).1)) jy = jx := by
            simp [jx, jy]
          simpa [transposeCoords, permAction] using congrArg
            (fun q => (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val q) hswap
        rw [hright, hparent w jx hjxA, hxeqA]
      · rw [hparent (transposeCoords x y w) z hz]
        have hzx' : eDom ⟨z, hz⟩ ≠ x := by
          intro h
          apply hzx
          have h' := congrArg (fun t => (eDom.symm t).1) h
          simpa [jx] using h'
        have hzy' : eDom ⟨z, hz⟩ ≠ y := by
          intro h
          apply hzy
          have h' := congrArg (fun t => (eDom.symm t).1) h
          simpa [jy] using h'
        have hleft :
            (lowerColorEquiv c ((transposeCoords x y w).val (eDom ⟨z, hz⟩))).1 =
              (lowerColorEquiv c (w.val (eDom ⟨z, hz⟩))).1 := by
          simp [transposeCoords, permAction,
            Equiv.swap_apply_of_ne_of_ne hzx' hzy']
        rw [hleft]
        have hright :
            (transposeCoords ((peelDomainEquiv A).symm x) ((peelDomainEquiv A).symm y)
              (multislicePeelMap hsum A (multisliceToPeelFiber A w))).val z =
              (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val z := by
          have hzxExact : z ≠ (eDom.symm x).1 := by simpa [jx] using hzx
          have hzyExact : z ≠ (eDom.symm y).1 := by simpa [jy] using hzy
          have hswap :
              (Equiv.swap ((eDom.symm x).1) ((eDom.symm y).1)) z = z :=
            Equiv.swap_apply_of_ne_of_ne hzxExact hzyExact
          simpa [transposeCoords, permAction] using congrArg
            (fun q => (multislicePeelMap hsum A (multisliceToPeelFiber A w)).val q) hswap
        rw [hright, hparent w z hz]

theorem four_term_square_le {x y z w δ : ℝ}
    (h1 : x ^ 2 ≤ δ) (h2 : y ^ 2 ≤ δ) (h3 : z ^ 2 ≤ δ) (h4 : w ^ 2 ≤ δ) :
    (x + y + z + w) ^ 2 ≤ 16 * δ := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (x - w),
    sq_nonneg (y - z), sq_nonneg (y - w), sq_nonneg (z - w)]

set_option maxHeartbeats 1000000 in
theorem peeledRestriction_pairInfluence_le {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (f : Multislice m (c + 1) κ → ℝ)
    (a0 : ℝ) (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (base : Fin c → ℝ) (pattern : Fin m → Fin c → Bool)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (v : Fin c → Bool)
    (hrows : ∀ j i,
      (a j i.castSucc - a j (Fin.last c) - base i -
        (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (hA : ∀ j, j ∉ A.1 → pattern j = v) :
    ∀ x y : Fin (m - κ (Fin.last c)),
      pairInfluence x y (peeledRestriction hsum A f) ≤ 16 * δ := by
  let eDom := peelDomainEquiv A
  have hredsum : ∑ i : Fin c, lowerColorWeights κ i = m - κ (Fin.last c) :=
    lowerColorWeights_sum hsum
  let : Nonempty (Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :=
    Multislice.nonempty hredsum
  have hparent (w0 : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ))
      (z0 : Fin m) (hz0 : z0 ∉ A.1) :
      (multislicePeelMap hsum A (multisliceToPeelFiber A w0)).val z0 =
        (lowerColorEquiv c (w0.val (eDom ⟨z0, hz0⟩))).1 := by
    change extendFun (Fin m) (Fin (c + 1)) (Fin.last c) A.1
        (multisliceToPeelFiber A w0).val z0 = _
    rw [extendFun_of_not_mem (Fin m) (Fin (c + 1)) hz0]
    rfl
  intro x y
  by_cases hxy : x = y
  · subst y
    simpa using (show (0 : ℝ) ≤ 16 * δ by nlinarith)
  · let jx : Fin m := (eDom.symm x).1
    let jy : Fin m := (eDom.symm y).1
    have hjxA : jx ∉ A.1 := (eDom.symm x).property
    have hjyA : jy ∉ A.1 := (eDom.symm y).property
    have hjxy : jx ≠ jy := by
      intro h
      apply hxy
      have hs : eDom.symm x = eDom.symm y := Subtype.ext h
      simpa using congrArg eDom hs
    have hmap := multislicePeelMap_transpose hsum A x y hxy
    have hdiff (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
        peeledRestriction hsum A f w -
            peeledRestriction hsum A f (transposeCoords x y w) =
          f (multislicePeelMap hsum A (multisliceToPeelFiber A w)) -
            f (transposeCoords jx jy
              (multislicePeelMap hsum A (multisliceToPeelFiber A w))) := by
      dsimp [peeledRestriction]
      rw [hmap]
    have hcoeff (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
        f (multislicePeelMap hsum A (multisliceToPeelFiber A w)) -
            f (transposeCoords jx jy
              (multislicePeelMap hsum A (multisliceToPeelFiber A w))) =
          a jx ((lowerColorEquiv c (w.val x)).1) -
              a jx ((lowerColorEquiv c (w.val y)).1) -
              a jy ((lowerColorEquiv c (w.val x)).1) +
              a jy ((lowerColorEquiv c (w.val y)).1) := by
      rw [hrepr]
      simp only [sum_coeff_mul_coordIndicator]
      have h := coeffEval_sub_transpose a
        (multislicePeelMap hsum A (multisliceToPeelFiber A w)) hjxy
      rw [hparent w jx hjxA, hparent w jy hjyA] at h
      simpa [jx, jy] using h
    have hrect (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
        (a jx ((lowerColorEquiv c (w.val x)).1) -
              a jx ((lowerColorEquiv c (w.val y)).1) -
              a jy ((lowerColorEquiv c (w.val x)).1) +
              a jy ((lowerColorEquiv c (w.val y)).1)) ^ 2 ≤ 16 * δ := by
      let ix : Fin c := w.val x
      let iy : Fin c := w.val y
      have hpx := hA jx hjxA
      have hpy := hA jy hjyA
      have h1 := hrows jx ix
      have h2 := hrows jx iy
      have h3 := hrows jy ix
      have h4 := hrows jy iy
      rw [show (lowerColorEquiv c (w.val x)).1 = ix.castSucc by rfl,
        show (lowerColorEquiv c (w.val y)).1 = iy.castSucc by rfl]
      let r1 : ℝ := a jx ix.castSucc - a jx (Fin.last c) - base ix -
        (if v ix then (1 : ℝ) else 0)
      let r2 : ℝ := a jx iy.castSucc - a jx (Fin.last c) - base iy -
        (if v iy then (1 : ℝ) else 0)
      let r3 : ℝ := a jy ix.castSucc - a jy (Fin.last c) - base ix -
        (if v ix then (1 : ℝ) else 0)
      let r4 : ℝ := a jy iy.castSucc - a jy (Fin.last c) - base iy -
        (if v iy then (1 : ℝ) else 0)
      have h1' : r1 ^ 2 ≤ δ := by simpa [r1, hpx] using h1
      have h2' : r2 ^ 2 ≤ δ := by simpa [r2, hpx] using h2
      have h3' : r3 ^ 2 ≤ δ := by simpa [r3, hpy] using h3
      have h4' : r4 ^ 2 ≤ δ := by simpa [r4, hpy] using h4
      have hfour := four_term_square_le (x := r1) (y := -r2) (z := -r3) (w := r4)
        h1' (by simpa using h2') (by simpa using h3') h4'
      have heq :
          a jx ix.castSucc - a jx iy.castSucc - a jy ix.castSucc +
              a jy iy.castSucc =
            r1 - r2 - r3 + r4 := by
        dsimp [r1, r2, r3, r4]
        ring
      rw [heq]
      convert hfour using 1
    have hpoint (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
        (peeledRestriction hsum A f w -
          peeledRestriction hsum A f (transposeCoords x y w)) ^ 2 ≤ 16 * δ := by
      rw [hdiff w, hcoeff w]
      exact hrect w
    have havg := Probability.avg_le_avg hpoint
    rw [Probability.avg_const] at havg
    exact havg

/-- The signed coefficient rectangle is controlled by the Boolean-distance error on its
two-coordinate fibre. This is the coefficient-isolation estimate before the reference-colour
elimination in Filmus §3.2.1. -/
theorem coefficientRectangle_dist_bound {m c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ x : Fin c, κ x = m + 1) (hpos : ∀ x, 0 < κ x)
    (f : Multislice (m + 1) c κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin (m + 1) → Fin c → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin (m + 1),
      ∑ i : Fin c, a j i * coordIndicator j i u)
    (j1 j2 : Fin (m + 1)) (hj : j1 ≠ j2) (i1 i2 : Fin c) (hi : i1 ≠ i2) :
    distToSet (a j1 i1 - a j1 i2 - a j2 i1 + a j2 i2)
        ({0, -1, 1} : Finset ℝ) ^ 2 ≤
      4 * ε /
        ((κ i1 : ℝ) * (κ i2 : ℝ) / ((m + 1 : ℝ) * (m : ℝ))) := by
  let rect : ℝ := a j1 i1 - a j1 i2 - a j2 i1 + a j2 i2
  let err : Multislice (m + 1) c κ → ℝ := fun u =>
    distToSet (f u) ({0, 1} : Finset ℝ) ^ 2
  let event : Multislice (m + 1) c κ → ℝ := fun u =>
    if u.val j1 = i1 ∧ u.val j2 = i2 then (1 : ℝ) else 0
  have htrans (u : Multislice (m + 1) c κ) :
      f u - f (transposeCoords j1 j2 u) =
        a j1 (u.val j1) - a j1 (u.val j2) -
          a j2 (u.val j1) + a j2 (u.val j2) := by
    rw [hrepr]
    simp only [sum_coeff_mul_coordIndicator]
    linarith [coeffEval_sub_transpose a u hj]
  have hpoint (u : Multislice (m + 1) c κ) :
      (1 / 2 : ℝ) * distToSet rect ({0, -1, 1} : Finset ℝ) ^ 2 * event u ≤
        err u + err (transposeCoords j1 j2 u) := by
    by_cases hevent : u.val j1 = i1 ∧ u.val j2 = i2
    · dsimp [event]
      rw [ite_eq_left hevent, mul_one]
      have hrect :
          f u - f (transposeCoords j1 j2 u) = rect := by
        rw [htrans u]
        simp [rect, hevent.1, hevent.2]
      have hdist := distToSet_sub_sq_lower_bound (f u)
        (f (transposeCoords j1 j2 u))
      rw [hrect] at hdist
      simpa [err] using hdist
    · dsimp [event]
      rw [ite_eq_right hevent, mul_zero]
      exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  let swapEquiv := transposeCoordsEquiv (κ := κ) j1 j2
  have havgSwap : Probability.avg (fun u => err (transposeCoords j1 j2 u)) = Probability.avg err := by
    unfold Probability.avg
    rw [show (∑ u : Multislice (m + 1) c κ, err (transposeCoords j1 j2 u)) =
        ∑ u : Multislice (m + 1) c κ, err u by
      have hsum' := swapEquiv.sum_comp err
      dsimp [swapEquiv, transposeCoordsEquiv] at hsum'
      exact hsum']
  have haggregate := Probability.avg_le_avg hpoint
  have hprob := pairColourEvent_avg hsum hpos j1 j2 hj i1 i2 hi
  rw [Probability.avg_mul_left, Probability.avg_add, havgSwap, hprob] at haggregate
  have hnonneg : 0 ≤ Probability.avg err := by
    unfold Probability.avg
    apply div_nonneg
    · exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
    · positivity
  have hε : 0 ≤ ε := by linarith [herror, hnonneg]
  have hprobpos : 0 < (κ i1 : ℝ) * (κ i2 : ℝ) / ((m + 1 : ℝ) * (m : ℝ)) := by
    have hi1R : 0 < (κ i1 : ℝ) := by exact_mod_cast hpos i1
    have hi2R : 0 < (κ i2 : ℝ) := by exact_mod_cast hpos i2
    have hmR : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  apply (le_div_iff₀ hprobpos).2
  nlinarith [haggregate, herror]

set_option maxHeartbeats 1000000 in
/-- `coefficientRectangle_dist_bound` on an `n`-point multislice with `1 < n`, rather than on
`m + 1` points. The proof transports the affine sum and its error average along the cast
`n = (n - 1) + 1`. -/
theorem coefficientRectangle_dist_bound_general {n c : ℕ} {κ : Fin c → ℕ}
    (hn : 1 < n) (hsum : ∑ x : Fin c, κ x = n) (hpos : ∀ x, 0 < κ x)
    (f : Multislice n c κ → ℝ) (ε : ℝ)
    (herror : Probability.avg (fun u =>
      distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (a0 : ℝ) (a : Fin n → Fin c → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin n,
      ∑ i : Fin c, a j i * coordIndicator j i u)
    (j1 j2 : Fin n) (hj : j1 ≠ j2) (i1 i2 : Fin c) (hi : i1 ≠ i2) :
    distToSet (a j1 i1 - a j1 i2 - a j2 i1 + a j2 i2)
        ({0, -1, 1} : Finset ℝ) ^ 2 ≤
      4 * ε /
        ((κ i1 : ℝ) * (κ i2 : ℝ) / ((n : ℝ) * (n - 1 : ℝ))) := by
  let m := n - 1
  have hdim : m + 1 = n := by
    dsimp [m]
    omega
  let eCast := multisliceCastEquiv (κ := κ) hdim
  let fCast : Multislice (m + 1) c κ → ℝ := fun u => f (eCast u)
  let aCast : Fin (m + 1) → Fin c → ℝ := fun j i =>
    a ((Fin.castOrderIso hdim) j) i
  have hsumCast : ∑ x : Fin c, κ x = m + 1 := by
    dsimp [m]
    omega
  have herrorCast : Probability.avg (fun u : Multislice (m + 1) c κ =>
      distToSet (fCast u) ({0, 1} : Finset ℝ) ^ 2) = ε := by
    have he := Probability.avg_equiv eCast
      (fun u : Multislice n c κ =>
        distToSet (f u) ({0, 1} : Finset ℝ) ^ 2)
    simpa only [fCast] using he.trans herror
  have hreprCast : fCast = fun u => a0 + ∑ j : Fin (m + 1),
      ∑ i : Fin c, aCast j i * coordIndicator j i u := by
    funext u
    change f (eCast u) = _
    rw [hrepr]
    change a0 + ∑ j : Fin n, ∑ i : Fin c, a j i *
        coordIndicator j i (eCast u) =
      a0 + ∑ j : Fin (m + 1), ∑ i : Fin c,
        aCast j i * coordIndicator j i u
    have hs := (Fin.castOrderIso hdim).sum_comp
      (fun j : Fin n => ∑ i : Fin c, a j i * coordIndicator j i (eCast u))
    have hs' : (∑ j : Fin n, ∑ i : Fin c, a j i *
        coordIndicator j i (eCast u)) =
        ∑ j : Fin (m + 1), ∑ i : Fin c,
          aCast j i * coordIndicator j i u := by
      symm
      rw [← hs]
      apply Finset.sum_congr rfl
      intro j hj'
      apply Finset.sum_congr rfl
      intro i hi'
      rfl
    rw [hs']
  have hj' : (Fin.castOrderIso hdim).symm j1 ≠
      (Fin.castOrderIso hdim).symm j2 := by
    intro h
    apply hj
    exact congrArg (Fin.castOrderIso hdim) h
  have hcast := coefficientRectangle_dist_bound hsumCast hpos fCast ε herrorCast
      a0 aCast hreprCast
      ((Fin.castOrderIso hdim).symm j1) ((Fin.castOrderIso hdim).symm j2)
      hj' i1 i2 hi
  have hcast' : distToSet (a j1 i1 - a j1 i2 - a j2 i1 + a j2 i2)
      ({0, -1, 1} : Finset ℝ) ^ 2 ≤
      4 * ε /
        ((κ i1 : ℝ) * (κ i2 : ℝ) /
          (((m + 1 : ℕ) : ℝ) * ((m : ℕ) : ℝ))) := by
    simpa [aCast, eCast] using hcast
  simpa [m, Nat.cast_sub (by omega : 1 ≤ n)] using hcast'

/-! The first clustering step in Filmus §3.2.1: after choosing the least
coefficient in each colour column, the three-point pairwise estimate becomes a
Boolean rounding estimate. -/

/-- If every pair of entries in a coefficient column differs by a quantity close to
`{0, -1, 1}`, then all entries are close to either the column minimum or that minimum plus
one. This is the row-rounding step used before the four-coordinate pattern argument. -/
theorem coefficient_rows_two_cluster {n c : ℕ} (hn : 0 < n)
    (coeff : Fin n → Fin c → ℝ) (δ : ℝ) (hδ : 0 ≤ δ)
    (hpairs : ∀ i : Fin c, ∀ j1 j2 : Fin n, j1 ≠ j2 →
      distToSet (coeff j1 i - coeff j2 i) ({0, -1, 1} : Finset ℝ) ^ 2 ≤ δ) :
    ∃ base : Fin c → ℝ, ∀ j i,
      distToSet (coeff j i - base i) ({0, 1} : Finset ℝ) ^ 2 ≤ δ := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let minIndex : Fin c → Fin n := fun i =>
    Classical.choose (Finite.exists_min (fun j : Fin n => coeff j i))
  have hmin : ∀ i : Fin c, ∀ j : Fin n,
      coeff (minIndex i) i ≤ coeff j i := by
    intro i j
    exact Classical.choose_spec (Finite.exists_min (fun j : Fin n => coeff j i)) j
  refine ⟨fun i => coeff (minIndex i) i, ?_⟩
  intro j i
  by_cases hji : j = minIndex i
  · subst j
    rw [sub_self, distToSet_zero_one_sq]
    norm_num
    exact hδ
  · have hnonneg : 0 ≤ coeff j i - coeff (minIndex i) i :=
      sub_nonneg.mpr (hmin i j)
    change distToSet (coeff j i - coeff (minIndex i) i)
      ({0, 1} : Finset ℝ) ^ 2 ≤ δ
    rw [← distToSet_nonneg_zero_pm_one_eq_zero_one _ hnonneg]
    exact hpairs i j (minIndex i) hji

/-- Midpoint rounding turns the row-wise two-cluster estimate into binary row patterns. -/
theorem coefficient_rows_midpoint_pattern {n c : ℕ} (coeff : Fin n → Fin c → ℝ)
    (base : Fin c → ℝ)
    (δ : ℝ) (hrows : ∀ j i,
      distToSet (coeff j i - base i) ({0, 1} : Finset ℝ) ^ 2 ≤ δ) :
    ∃ pattern : Fin n → Fin c → Bool, ∀ j i,
      (coeff j i - base i - (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ := by
  let pattern : Fin n → Fin c → Bool := fun j i =>
    if (2 : ℝ)⁻¹ + base i < coeff j i then true else false
  refine ⟨pattern, ?_⟩
  intro j i
  have hdist := hrows j i
  rw [distToSet_zero_one_sq] at hdist
  by_cases h : coeff j i - base i ≤ (1 / 2 : ℝ)
  · rw [ite_eq_left h] at hdist
    have h' : ¬(2 : ℝ)⁻¹ + base i < coeff j i := by linarith
    simpa [pattern, h'] using hdist
  · rw [ite_eq_right h] at hdist
    have h' : (2 : ℝ)⁻¹ + base i < coeff j i := by linarith
    simpa [pattern, h'] using hdist

/-- Pigeonhole supplies two coordinates carrying the same binary colour pattern. -/
theorem coefficient_pattern_repeated {n c : ℕ} (hn : 2 ^ c < n)
    (pattern : Fin n → Fin c → Bool) :
    ∃ v : Fin c → Bool, ∃ j1 j2 : Fin n, j1 ≠ j2 ∧
      pattern j1 = v ∧ pattern j2 = v := by
  have hcard : Fintype.card (Fin c → Bool) < Fintype.card (Fin n) := by
    simpa using hn
  obtain ⟨j1, j2, hj, hpat⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt pattern hcard
  exact ⟨pattern j1, j1, j2, hj, rfl, hpat.symm⟩

/-- The large-error case of the inductive proof (§3.2), which does not use the induction
hypothesis: if `E[dist(f,{0,1})²] = ε ≥ ε₀`, then `E[f²] ≤ (2 + 2/ε₀) ε`. -/
theorem fkn_large_error_constant_fallback {n c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i : Fin c, κ i = n)
    (f : Multislice n c κ → ℝ) (ε ε₀ : ℝ)
    (hε₀ : 0 < ε₀)
    (herror : Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε)
    (hlarge : ε₀ ≤ ε) :
    Probability.avg (fun u => (f u) ^ 2) ≤ (2 + 2 / ε₀) * ε := by
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hpoint (x : ℝ) : x ^ 2 ≤
      2 * distToSet x ({0, 1} : Finset ℝ) ^ 2 + 2 := by
    rw [distToSet_zero_one_sq]
    split_ifs with hx
    · nlinarith
    · nlinarith [sq_nonneg (x - 2)]
  have havg := Probability.avg_le_avg (f := fun u : Multislice n c κ => (f u) ^ 2)
    (g := fun u => 2 * distToSet (f u) ({0, 1} : Finset ℝ) ^ 2 + 2)
    (fun u => hpoint (f u))
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_const, herror] at havg
  have hε : 0 ≤ ε := le_trans (le_of_lt hε₀) hlarge
  calc
    Probability.avg (fun u => (f u) ^ 2) ≤ 2 * ε + 2 := havg
    _ ≤ (2 + 2 / ε₀) * ε := by
      have hdiv' : (2 : ℝ) ≤ (2 * ε) / ε₀ := by
        apply (le_div_iff₀ hε₀).2
        nlinarith
      have hdiv : 2 ≤ (2 / ε₀) * ε := by
        convert hdiv' using 1; ring
      nlinarith

/-- A nonempty multislice has weights summing to the number of points. -/
theorem multislice_sum_weights_of_mem {n c : ℕ} {κ : Fin c → ℕ}
    (u : Multislice n c κ) : ∑ i : Fin c, κ i = n := by
  have hcard : Fintype.card (Fin n) =
      ∑ i ∈ (Finset.univ : Finset (Fin c)),
        (Finset.univ.filter (fun j : Fin n => u.val j = i)).card := by
    exact Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin c))) (f := u.val) (by
        intro j hj
        exact Finset.mem_univ _)
  rw [Fintype.card_fin] at hcard
  simpa [u.property] using hcard.symm

/-- The large-error case of `fkn_multislice_induction`: the constant `0` is a Boolean dictator
within `(2 + 2/ε₀) ε` of `f`. -/
theorem fkn_multislice_large_error_branch {n c : ℕ} {κ : Fin c → ℕ}
    (hsum : ∑ i : Fin c, κ i = n)
    (f : Multislice n c κ → ℝ) (ε ε₀ : ℝ) (hε₀ : 0 < ε₀)
    (herror : Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε)
    (hlarge : ε₀ ≤ ε) :
    ∃ g : Multislice n c κ → ℝ, IsBooleanDictator g ∧
      Probability.avg (fun u => (f u - g u) ^ 2) ≤ (2 + 2 / ε₀) * ε := by
  let g : Multislice n c κ → ℝ := fun _ => 0
  refine ⟨g, ?_, ?_⟩
  · refine ⟨Or.inl ⟨0, by funext u; rfl⟩, ?_⟩
    intro u
    exact Or.inl rfl
  · simpa [g] using fkn_large_error_constant_fallback hsum f ε ε₀ hε₀ herror hlarge

/-- The constant-piece criterion, Lemma 3.3 of the paper. The `c`-colour case of Theorem 3.1
enters as the hypothesis `happly`. If `f` has degree one, distance-to-Boolean error `ε`, and all
pairwise influences at most `η`, with `2η + 8Kε < ρ²`, then `f` is `Kε`-close to a constant
`C ∈ {0,1}` and its mean is within `√(Kε)` of `C`. -/
theorem fkn_constant_piece_criterion {n c : ℕ} {κ : Fin c → ℕ} {ρ K ε η : ℝ}
    (hc : 2 ≤ c) (hρ : 0 < ρ) (hn : 1 < n)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i)
    (hbal : IsBalanced n c κ ρ)
    (happly : ∀ (q : Multislice n c κ → ℝ) (δ : ℝ), IsDegreeOne q →
      Probability.avg (fun u => distToSet (q u) ({0, 1} : Finset ℝ) ^ 2) = δ →
      ∃ g : Multislice n c κ → ℝ, IsBooleanDictator g ∧
        Probability.avg (fun u => (q u - g u) ^ 2) ≤ K * δ)
    (f : Multislice n c κ → ℝ) (hf : IsDegreeOne f)
    (herror : Probability.avg (fun u => distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε)
    (hinf : ∀ j1 j2 : Fin n, pairInfluence j1 j2 f ≤ η)
    (hsmall : 2 * η + 8 * K * ε < ρ ^ 2) :
    ∃ C : ℝ, (C = 0 ∨ C = 1) ∧
      Probability.avg (fun u => (f u - C) ^ 2) ≤ K * ε ∧
      (Probability.avg f - C) ^ 2 ≤ K * ε := by
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hmean_sq (C : ℝ) : (Probability.avg f - C) ^ 2 ≤
      Probability.avg (fun u => (f u - C) ^ 2) := by
    simpa [Probability.avg_sub, Probability.avg_const] using
      (Probability.sq_avg_le_avg_sq_finite (fun u : Multislice n c κ => f u - C))
  obtain ⟨g, hgdict, hgbound⟩ := happly f ε hf herror
  rcases hgdict.1 with ⟨C, hCg⟩ | ⟨j, h, hCg⟩
  · rcases hgdict.2 (Classical.choice (Multislice.nonempty hsum)) with h0 | h1
    · refine ⟨0, Or.inl rfl, ?_⟩
      have hC0 : C = 0 := by simpa [hCg] using h0
      refine ⟨?_, ?_⟩
      · simpa [hCg, hC0] using hgbound
      · exact (hmean_sq 0).trans (by simpa [hCg, hC0] using hgbound)
    · refine ⟨1, Or.inr rfl, ?_⟩
      have hC1 : C = 1 := by simpa [hCg] using h1
      refine ⟨?_, ?_⟩
      · simpa [hCg, hC1] using hgbound
      · exact (hmean_sq 1).trans (by simpa [hCg, hC1] using hgbound)
  · let i0 : Fin c := ⟨0, by omega⟩
    have hbool (i : Fin c) : h i = 0 ∨ h i = 1 := by
      let u0 : Multislice n c κ := Classical.choice (Multislice.nonempty hsum)
      obtain ⟨q, hq⟩ := exists_coord_of_pos u0 i (hpos i)
      let u := transposeCoords j q u0
      have hu : u.val j = i := by
        by_cases hqj : q = j
        · subst q
          simpa [u] using hq
        · simp [u, transposeCoords, permAction, hq, Equiv.swap_apply_left]
      rcases hgdict.2 u with hu0 | hu1
      · left
        simpa [hCg, hu] using hu0
      · right
        simpa [hCg, hu] using hu1
    have hi0bool := hbool i0
    by_cases hconst : ∀ i : Fin c, h i = h i0
    · rcases hi0bool with hi0 | hi0
      · refine ⟨0, Or.inl rfl, ?_⟩
        have hgeq : g = fun _ => 0 := by
          rw [hCg]
          funext u
          rw [hconst (u.val j), hi0]
        refine ⟨?_, ?_⟩
        · simpa [hgeq] using hgbound
        · exact (hmean_sq 0).trans (by simpa [hgeq] using hgbound)
      · refine ⟨1, Or.inr rfl, ?_⟩
        have hgeq : g = fun _ => 1 := by
          rw [hCg]
          funext u
          rw [hconst (u.val j), hi0]
        refine ⟨?_, ?_⟩
        · simpa [hgeq] using hgbound
        · exact (hmean_sq 1).trans (by simpa [hgeq] using hgbound)
    · push Not at hconst
      obtain ⟨i1, hi1⟩ := hconst
      have hi1bool := hbool i1
      have hi_ne : i1 ≠ i0 := by
        intro heq
        apply hi1
        rw [heq]
      have hvals : (h i1 = 0 ∧ h i0 = 1) ∨ (h i1 = 1 ∧ h i0 = 0) := by
        rcases hi1bool with hi10 | hi11 <;> rcases hi0bool with hi00 | hi01
        · exfalso; apply hi1; rw [hi10, hi00]
        · exact Or.inl ⟨hi10, hi01⟩
        · exact Or.inr ⟨hi11, hi00⟩
        · exfalso; apply hi1; rw [hi11, hi01]
      have hj2one : 1 < n := hn
      have hj2zero : 0 < n := by omega
      let j2 : Fin n := if j.val = 0 then ⟨1, hj2one⟩ else ⟨0, hj2zero⟩
      have hj2 : j2 ≠ j := by
        by_cases hj0 : j.val = 0
        · intro heq
          have hval := congrArg Fin.val heq
          simp [j2, hj0] at hval
        · intro heq
          have hval := congrArg Fin.val heq
          have hzero : j.val = 0 := by simpa [j2, hj0] using hval.symm
          exact hj0 hzero
      have hpairprob : ρ ^ 2 ≤
          (κ i1 : ℝ) * (κ i0 : ℝ) /
            ((n : ℝ) * (n - 1 : ℝ)) := by
        have hρ1 := hbal i1
        have hρ0 := hbal i0
        have hnR : 0 < (n : ℝ) := by positivity
        have hn1R : 0 < (n - 1 : ℝ) := by
          have hn1R' : (1 : ℝ) < (n : ℝ) := by
            exact_mod_cast hn
          linarith
        have hden : 0 < ((n : ℝ) * (n - 1 : ℝ)) := mul_pos hnR hn1R
        have hρn : 0 ≤ ρ * (n : ℝ) := by positivity
        have hκ0R : 0 ≤ (κ i0 : ℝ) := by positivity
        have hρsq : 0 ≤ ρ ^ 2 := sq_nonneg _
        have hinner : (n : ℝ) * (n - 1 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        have hscale : ρ ^ 2 * ((n : ℝ) * (n - 1 : ℝ)) ≤
            ρ ^ 2 * ((n : ℝ) * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hinner hρsq
        have hprod : (ρ * (n : ℝ)) * (ρ * (n : ℝ)) ≤
            (κ i1 : ℝ) * (κ i0 : ℝ) := by
          exact (mul_le_mul_of_nonneg_left hρ0 hρn).trans
            (mul_le_mul_of_nonneg_right hρ1 hκ0R)
        apply (le_div_iff₀ hden).2
        calc
          ρ ^ 2 * ((n : ℝ) * (n - 1 : ℝ)) ≤
              ρ ^ 2 * ((n : ℝ) * (n : ℝ)) := hscale
          _ = (ρ * (n : ℝ)) * (ρ * (n : ℝ)) := by ring
          _ ≤ (κ i1 : ℝ) * (κ i0 : ℝ) := by
            exact hprod
      have hevent (u : Multislice n c κ) :
          (if u.val j = i1 ∧ u.val j2 = i0 then (1 : ℝ) else 0) ≤
            (g u - g (transposeCoords j j2 u)) ^ 2 := by
        by_cases huv : u.val j = i1 ∧ u.val j2 = i0
        · rw [ite_eq_left huv]
          rcases hvals with ⟨hi10, hi01⟩ | ⟨hi11, hi00⟩
          · have hgu : g u = 0 := by simp [hCg, huv.1, hi10]
            have hgv : g (transposeCoords j j2 u) = 1 := by
              simp [hCg, transposeCoords, permAction, huv.2, Equiv.swap_apply_left]
              rw [hi01]
            rw [hgu, hgv]
            norm_num
          · have hgu : g u = 1 := by simp [hCg, huv.1, hi11]
            have hgv : g (transposeCoords j j2 u) = 0 := by
              simp [hCg, transposeCoords, permAction, huv.2, Equiv.swap_apply_left]
              rw [hi00]
            rw [hgu, hgv]
            norm_num
        · rw [ite_eq_right huv]
          exact sq_nonneg _
      have hginf_lower : ρ ^ 2 ≤ pairInfluence j j2 g := by
        have havg := Probability.avg_le_avg hevent
        have hsum' : ∑ i : Fin c, κ i = (n - 1) + 1 := by omega
        let hdim : n - 1 + 1 = n := by omega
        let eCast := multisliceCastEquiv (κ := κ) hdim
        let j' : Fin (n - 1 + 1) := (Fin.castOrderIso hdim).symm j
        let j2' : Fin (n - 1 + 1) := (Fin.castOrderIso hdim).symm j2
        have hj' : j' ≠ j2' := by
          intro h
          apply hj2
          apply Fin.ext
          simpa [j', j2'] using (congrArg Fin.val h).symm
        have hpair := pairColourEvent_avg (m := n - 1) hsum' hpos j' j2'
          hj' i1 i0 hi_ne
        have htransport := avg_multisliceCastEquiv hdim
          (fun u : Multislice (n - 1 + 1) c κ =>
            if u.val j' = i1 ∧ u.val j2' = i0 then (1 : ℝ) else 0)
        have hpair' : Probability.avg (fun u : Multislice n c κ =>
            if u.val j = i1 ∧ u.val j2 = i0 then (1 : ℝ) else 0) =
            (κ i1 : ℝ) * (κ i0 : ℝ) / ((n : ℝ) * (n - 1 : ℝ)) := by
          calc
            _ = Probability.avg (fun u : Multislice n c κ =>
                if ((eCast.symm u).val j' = i1 ∧
                    (eCast.symm u).val j2' = i0) then (1 : ℝ) else 0) := by
              apply congrArg Probability.avg
              funext u
              simp [eCast, multisliceCastEquiv, j', j2']
            _ = Probability.avg (fun u : Multislice (n - 1 + 1) c κ =>
                if u.val j' = i1 ∧ u.val j2' = i0 then (1 : ℝ) else 0) := htransport
            _ = _ := by
              simpa [Nat.cast_sub (by omega : 1 ≤ n)] using hpair
        rw [hpair'] at havg
        exact hpairprob.trans havg
      have hswap : Probability.avg (fun u =>
          (f (transposeCoords j j2 u) - g (transposeCoords j j2 u)) ^ 2) =
          Probability.avg (fun u => (f u - g u) ^ 2) := by
        have hsum' := (transposeCoordsEquiv (κ := κ) j j2).sum_comp
          (fun u => (f u - g u) ^ 2)
        unfold Probability.avg
        change (∑ u : Multislice n c κ,
          (f (transposeCoords j j2 u) - g (transposeCoords j j2 u)) ^ 2) /
            (Fintype.card (Multislice n c κ) : ℝ) = _
        exact congrArg (fun z : ℝ => z / (Fintype.card (Multislice n c κ) : ℝ))
          (by simpa [transposeCoordsEquiv] using hsum')
      have hpoint (u : Multislice n c κ) :
          (g u - g (transposeCoords j j2 u)) ^ 2 ≤
            2 * (f u - f (transposeCoords j j2 u)) ^ 2 +
              4 * (f u - g u) ^ 2 +
              4 * (f (transposeCoords j j2 u) - g (transposeCoords j j2 u)) ^ 2 := by
        let x := f u - f (transposeCoords j j2 u)
        let y := (f u - g u) - (f (transposeCoords j j2 u) - g (transposeCoords j j2 u))
        have hxy : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
          nlinarith [sq_nonneg (x - y)]
        have hy : y ^ 2 ≤ 2 * (f u - g u) ^ 2 +
            2 * (f (transposeCoords j j2 u) - g (transposeCoords j j2 u)) ^ 2 := by
          nlinarith [sq_nonneg ((f u - g u) +
            (f (transposeCoords j j2 u) - g (transposeCoords j j2 u)))]
        dsimp [x, y] at hxy hy ⊢
        nlinarith
      have hginf_upper := Probability.avg_le_avg hpoint
      rw [Probability.avg_add, Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left,
        Probability.avg_mul_left] at hginf_upper
      have hfinf : pairInfluence j j2 f ≤ η := hinf j j2
      change pairInfluence j j2 g ≤
        2 * pairInfluence j j2 f +
          4 * Probability.avg (fun u => (f u - g u) ^ 2) +
          4 * Probability.avg (fun u => (f (transposeCoords j j2 u) -
            g (transposeCoords j j2 u)) ^ 2) at hginf_upper
      rw [hswap] at hginf_upper
      nlinarith

/-- Lemma 3.3 with a cutoff: errors below `δ₀` are handled by `fkn_constant_piece_criterion`,
larger errors by the constant-zero estimate `fkn_large_error_constant_fallback`. -/
theorem fkn_constant_piece_with_cutoff {n c : ℕ} {κ : Fin c → ℕ}
    {ρ K η δ₀ δ : ℝ} (hc : 2 ≤ c) (hρ : 0 < ρ) (hn : 1 < n)
    (hsum : ∑ i : Fin c, κ i = n) (hpos : ∀ i, 0 < κ i)
    (hbal : IsBalanced n c κ ρ)
    (hK : 0 < K) (hδ₀ : 0 < δ₀)
    (happly : ∀ (q : Multislice n c κ → ℝ) (e : ℝ), IsDegreeOne q →
      Probability.avg (fun u => distToSet (q u) ({0, 1} : Finset ℝ) ^ 2) = e →
      ∃ g : Multislice n c κ → ℝ, IsBooleanDictator g ∧
        Probability.avg (fun u => (q u - g u) ^ 2) ≤ K * e)
    (q : Multislice n c κ → ℝ) (hq : IsDegreeOne q)
    (herror : Probability.avg (fun u => distToSet (q u) ({0, 1} : Finset ℝ) ^ 2) = δ)
    (hinf : ∀ j1 j2 : Fin n, pairInfluence j1 j2 q ≤ η)
    (hcut : 2 * η + 8 * K * δ₀ < ρ ^ 2) :
    ∃ C : ℝ, (C = 0 ∨ C = 1) ∧
      Probability.avg (fun u => (q u - C) ^ 2) ≤ max K (2 + 2 / δ₀) * δ ∧
      (Probability.avg q - C) ^ 2 ≤ max K (2 + 2 / δ₀) * δ := by
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  let L : ℝ := max K (2 + 2 / δ₀)
  have hδ : 0 ≤ δ := by
    rw [← herror]
    exact Probability.avg_nonneg (fun u => sq_nonneg _)
  by_cases hlarge : δ₀ ≤ δ
  · refine ⟨0, Or.inl rfl, ?_⟩
    have hzero : Probability.avg (fun u => (q u - 0) ^ 2) ≤
        (2 + 2 / δ₀) * δ := by
      simpa using fkn_large_error_constant_fallback hsum q δ δ₀ hδ₀ herror hlarge
    have hmean : (Probability.avg q - 0) ^ 2 ≤
        Probability.avg (fun u => (q u - 0) ^ 2) := by
      simpa [Probability.avg_sub, Probability.avg_const] using
        (Probability.sq_avg_le_avg_sq_finite (fun u : Multislice n c κ => q u - 0))
    constructor
    · exact hzero.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
    · exact (hmean.trans hzero).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  · have hsmall : δ < δ₀ := lt_of_not_ge hlarge
    obtain ⟨C, hC, hqC, hmeanC⟩ := fkn_constant_piece_criterion hc hρ hn hsum hpos
      hbal happly q hq herror hinf (by nlinarith)
    refine ⟨C, hC, ?_, ?_⟩
    · exact hqC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
    · exact hmeanC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)

set_option maxHeartbeats 1000000 in
/-- Lemma 3.3 applied to the restriction of `f` to a fixed last-colour set `A`. The lower-colour
function and its coefficients are derived from the coefficient representation of `f`, and the
`c`-colour case of Theorem 3.1 (`happly`) is applied on the reduced multislice. -/
theorem peeled_constant_piece_from_lower {m c : ℕ}
    {κ : Fin (c + 1) → ℕ} {ρ K δ₀ δ : ℝ}
    (hc : 2 ≤ c) (hρ : 0 < ρ)
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (hm : 1 < m - κ (Fin.last c)) (hpos : ∀ i, 0 < κ i)
    (hbal : IsBalanced m (c + 1) κ ρ)
    (hK : 0 < K) (hδ₀ : 0 < δ₀)
    (happly : ∀ (q : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) → ℝ)
      (e : ℝ), IsDegreeOne q →
      Probability.avg (fun u => distToSet (q u) ({0, 1} : Finset ℝ) ^ 2) = e →
      ∃ g : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) → ℝ,
        IsBooleanDictator g ∧ Probability.avg (fun u => (q u - g u) ^ 2) ≤ K * e)
    (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
    (f : Multislice m (c + 1) κ → ℝ) (a0 : ℝ) (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : f = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (base : Fin c → ℝ) (pattern : Fin m → Fin c → Bool) (v : Fin c → Bool)
    (hrows : ∀ j i,
      (a j i.castSucc - a j (Fin.last c) - base i -
        (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δ)
    (hA : ∀ j, j ∉ A.1 → pattern j = v)
    (hδ : 0 ≤ δ)
    (herror : Probability.avg (fun w =>
      distToSet ((peeledRestriction hsum A f) w) ({0, 1} : Finset ℝ) ^ 2) = δ)
    (hcut : 2 * (16 * δ₀) + 8 * K * δ₀ < ρ ^ 2) :
    ∃ C : ℝ, (C = 0 ∨ C = 1) ∧
      Probability.avg (fun w => (peeledRestriction hsum A f w - C) ^ 2) ≤
        max K (2 + 2 / δ₀) * δ ∧
      (Probability.avg (peeledRestriction hsum A f) - C) ^ 2 ≤
        max K (2 + 2 / δ₀) * δ := by
  have hredsum : ∑ i : Fin c, lowerColorWeights κ i =
      m - κ (Fin.last c) := lowerColorWeights_sum hsum
  have hposred : ∀ i : Fin c, 0 < lowerColorWeights κ i := by
    intro i
    exact hpos i.castSucc
  have hbalred : IsBalanced (m - κ (Fin.last c)) c (lowerColorWeights κ) ρ := by
    intro i
    have hbi := hbal i.castSucc
    have hρnonneg : 0 ≤ ρ := hρ.le
    have hle : κ (Fin.last c) ≤ m := by omega
    have hsize : ((m - κ (Fin.last c) : ℕ) : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Nat.sub_le m (κ (Fin.last c)))
    dsimp [lowerColorWeights]
    rw [Nat.cast_sub hle]
    nlinarith
  have hq : IsDegreeOne (peeledRestriction hsum A f) :=
    peeledRestriction_isDegreeOne hsum A f ⟨a0, a, hrepr⟩
  have hinf : ∀ x y : Fin (m - κ (Fin.last c)),
      pairInfluence x y (peeledRestriction hsum A f) ≤ 16 * δ :=
    peeledRestriction_pairInfluence_le hsum A f a0 a hrepr base pattern δ hδ v hrows hA
  let q := peeledRestriction hsum A f
  let : Nonempty (Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :=
    Multislice.nonempty hredsum
  by_cases hlarge : δ₀ ≤ δ
  · have hzero : Probability.avg (fun w => (q w - 0) ^ 2) ≤
        (2 + 2 / δ₀) * δ := by
      simpa [q] using fkn_large_error_constant_fallback hredsum q δ δ₀ hδ₀ herror hlarge
    have hmean : (Probability.avg q - 0) ^ 2 ≤ Probability.avg (fun w => (q w - 0) ^ 2) := by
      simpa [Probability.avg_sub, Probability.avg_const] using
        (Probability.sq_avg_le_avg_sq_finite (fun w => q w - 0))
    refine ⟨0, Or.inl rfl, ?_, ?_⟩
    · exact hzero.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
    · exact le_trans (le_trans hmean hzero)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
  · have hsmall : δ < δ₀ := lt_of_not_ge hlarge
    have hinf0 : ∀ x y : Fin (m - κ (Fin.last c)), pairInfluence x y q ≤ 16 * δ₀ := by
      intro x y
      have hxy := hinf x y
      exact hxy.trans (by nlinarith)
    obtain ⟨C, hC, hqC, hmeanC⟩ := fkn_constant_piece_criterion hc hρ hm hredsum
      hposred hbalred happly q hq herror hinf0 (by nlinarith)
    refine ⟨C, hC, ?_, ?_⟩
    · exact hqC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
    · exact hmeanC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)

set_option maxHeartbeats 1000000 in
/-- Choosing a Boolean constant for each last-colour set `A` and averaging the per-set bounds
over `A`. This is the ordered `E_A E_v` step in §3.2.2; the constant may depend on `A`. -/
theorem avg_peel_constant_piece {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (F : Multislice m (c + 1) κ → ℝ) (L : ℝ)
    (hpiece : ∀ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
      ∃ C : ℝ, (C = 0 ∨ C = 1) ∧
        Probability.avg (fun w =>
          (peeledRestriction hsum A F w - C) ^ 2) ≤
            L * Probability.avg (fun w =>
              distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2) ∧
        (Probability.avg (peeledRestriction hsum A F) - C) ^ 2 ≤
            L * Probability.avg (fun w =>
              distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2)) :
    ∃ Cfun : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ → ℝ,
      (∀ A, Cfun A = 0 ∨ Cfun A = 1) ∧
      Probability.avg (fun A => Probability.avg (fun w =>
        (peeledRestriction hsum A F w - Cfun A) ^ 2)) ≤
          L * Probability.avg (fun A => Probability.avg (fun w =>
            distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2)) ∧
      Probability.avg (fun A =>
        (Probability.avg (peeledRestriction hsum A F) - Cfun A) ^ 2) ≤
          L * Probability.avg (fun A => Probability.avg (fun w =>
            distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2)) := by
  classical
  let Cfun : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ → ℝ :=
    fun A => Classical.choose (hpiece A)
  have hCspec (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :=
    Classical.choose_spec (hpiece A)
  refine ⟨Cfun, ?_, ?_, ?_⟩
  · intro A
    exact (hCspec A).1
  · have hpoint : ∀ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        Probability.avg (fun w =>
          (peeledRestriction hsum A F w - Cfun A) ^ 2) ≤
          L * Probability.avg (fun w =>
            distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2) := by
      intro A
      exact (hCspec A).2.1
    have havg := Probability.avg_le_avg hpoint
    rw [Probability.avg_mul_left] at havg
    exact havg
  · have hpoint : ∀ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        (Probability.avg (peeledRestriction hsum A F) - Cfun A) ^ 2 ≤
          L * Probability.avg (fun w =>
            distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2) := by
      intro A
      exact (hCspec A).2.2
    have havg := Probability.avg_le_avg hpoint
    rw [Probability.avg_mul_left] at havg
    exact havg

set_option maxHeartbeats 1000000 in
/-- The conditional means form a degree-one function on the binary multislice obtained by
identifying each last-colour set with its indicator. Its distance-to-Boolean error is bounded by
the aggregated per-set error, so the two-colour case of Theorem 3.1 (`happly`) yields a single
Boolean constant close to the conditional means. -/
theorem peeledMean_constant_piece {m c : ℕ}
    {κ : Fin (c + 1) → ℕ} {ρ K L η : ℝ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (hm : 0 < m - κ (Fin.last c)) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hsumB : ∑ i : Fin 2, peelBinaryWeights (n := m) (k := κ (Fin.last c)) i = m)
    (hposB : ∀ i, 0 < peelBinaryWeights (n := m) (k := κ (Fin.last c)) i)
    (hbalB : IsBalanced m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) ρ)
    (happly : ∀ (q : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) → ℝ) (e : ℝ), IsDegreeOne q →
      Probability.avg (fun u => distToSet (q u) ({0, 1} : Finset ℝ) ^ 2) = e →
      ∃ g : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) → ℝ, IsBooleanDictator g ∧
        Probability.avg (fun u => (q u - g u) ^ 2) ≤ K * e)
    (F : Multislice m (c + 1) κ → ℝ) (a0 : ℝ) (a : Fin m → Fin (c + 1) → ℝ)
    (hrepr : F = fun u => a0 + ∑ j : Fin m,
      ∑ i : Fin (c + 1), a j i * coordIndicator j i u)
    (Cfun : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ → ℝ)
    (hC : ∀ A, Cfun A = 0 ∨ Cfun A = 1)
    (hmeanAgg : Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ =>
        (Probability.avg (peeledRestriction hsum A F) - Cfun A) ^ 2) ≤
      L * Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ =>
        Probability.avg (fun w =>
          distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2)))
    (hinf : ∀ j1 j2 : Fin m, pairInfluence j1 j2
      (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
        peeledMean hsum ((peelSetBinaryEquivOfWeights hsum).symm u) F) ≤ η)
    (hsmall : 2 * η + 8 * K *
        Probability.avg (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
          distToSet (peeledMean hsum ((peelSetBinaryEquivOfWeights hsum).symm u) F)
            ({0, 1} : Finset ℝ) ^ 2) < ρ ^ 2) :
    ∃ C : ℝ, (C = 0 ∨ C = 1) ∧
      Probability.avg (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
        (peeledMean hsum ((peelSetBinaryEquivOfWeights hsum).symm u) F - C) ^ 2) ≤
          K * (L * Probability.avg (fun A : peelSetType (α := Fin (c + 1))
            (a := Fin.last c) κ => Probability.avg (fun w =>
              distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2))) ∧
      (Probability.avg (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
        peeledMean hsum ((peelSetBinaryEquivOfWeights hsum).symm u) F) - C) ^ 2 ≤
          K * (L * Probability.avg (fun A : peelSetType (α := Fin (c + 1))
            (a := Fin.last c) κ => Probability.avg (fun w =>
              distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2))) := by
  let eSet := peelSetBinaryEquivOfWeights hsum
  let μ : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) → ℝ := fun u =>
    peeledMean hsum (eSet.symm u) F
  have hμdegree : IsDegreeOne μ := by
    dsimp [μ, eSet]
    exact peeledMean_binary_isDegreeOne hsum hm F a0 a hrepr
  have hμdist : Probability.avg (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
      distToSet (μ u) ({0, 1} : Finset ℝ) ^ 2) ≤
      L * Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ =>
        Probability.avg (fun w =>
          distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2)) := by
    have hpoint : ∀ A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ,
        distToSet (peeledMean hsum A F) ({0, 1} : Finset ℝ) ^ 2 ≤
          (Probability.avg (peeledRestriction hsum A F) - Cfun A) ^ 2 := by
      intro A
      have hmem : Cfun A ∈ ({0, 1} : Finset ℝ) := by
        rcases hC A with h0 | h1
        · simp [h0]
        · simp [h1]
      have hdist := distToSet_sq_le_sq_of_mem
        (Probability.avg (peeledRestriction hsum A F)) (Cfun A)
        ({0, 1} : Finset ℝ) hmem
      simpa [peeledMean] using hdist
    have havgPoint := Probability.avg_le_avg hpoint
    have htransport : Probability.avg (fun u : Multislice m 2
        (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
        distToSet (μ u) ({0, 1} : Finset ℝ) ^ 2) =
        Probability.avg (fun A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ =>
          distToSet (peeledMean hsum A F) ({0, 1} : Finset ℝ) ^ 2) := by
      dsimp [μ, eSet]
      exact Probability.avg_equiv (peelSetBinaryEquivOfWeights hsum).symm
        (fun A => distToSet (peeledMean hsum A F) ({0, 1} : Finset ℝ) ^ 2)
    rw [htransport]
    exact havgPoint.trans hmeanAgg
  let εμ : ℝ := Probability.avg (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
    distToSet (μ u) ({0, 1} : Finset ℝ) ^ 2)
  have hμerror : Probability.avg (fun u : Multislice m 2 (peelBinaryWeights (n := m) (k := κ (Fin.last c))) =>
      distToSet (μ u) ({0, 1} : Finset ℝ) ^ 2) = εμ := by rfl
  have hmB : 1 < m := by
    have h0 := hposB (0 : Fin 2)
    have h1 := hposB (1 : Fin 2)
    have hs := hsumB
    simp [peelBinaryWeights] at h0 h1 hs
    omega
  have hcrit := fkn_constant_piece_criterion (n := m) (c := 2)
    (κ := peelBinaryWeights (n := m) (k := κ (Fin.last c)))
    (by omega) hρ hmB hsumB hposB hbalB happly μ hμdegree hμerror hinf (by
      simpa [εμ, μ] using hsmall)
  rcases hcrit with ⟨C, hC0, hμC, hmeanC⟩
  have hμbound : K * εμ ≤ K * (L * Probability.avg (fun A : peelSetType
      (α := Fin (c + 1)) (a := Fin.last c) κ => Probability.avg (fun w =>
        distToSet (peeledRestriction hsum A F w) ({0, 1} : Finset ℝ) ^ 2))) :=
    mul_le_mul_of_nonneg_left hμdist hK
  refine ⟨C, hC0, ?_, ?_⟩
  · simpa [μ, eSet, εμ] using hμC.trans hμbound
  · simpa [μ, eSet, εμ] using hmeanC.trans hμbound

set_option maxHeartbeats 1000000 in
/-- The final square estimate inside a fixed-colour fibre: compare `f_{I,A}` first with its local
constant `C_A`, then compare `C_A` with the global constant `C` through the conditional mean. -/
theorem peeled_constant_reassembly_bound {m c : ℕ}
    {κ : Fin (c + 1) → ℕ}
    (hsum : ∑ i : Fin (c + 1), κ i = m)
    (F : Multislice m (c + 1) κ → ℝ) (L K D : ℝ)
    (Cfun : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ → ℝ)
    (C : ℝ)
    (hpiece : Probability.avg (fun A : peelSetType (α := Fin (c + 1))
        (a := Fin.last c) κ => Probability.avg (fun w =>
          (peeledRestriction hsum A F w - Cfun A) ^ 2)) ≤ L * D)
    (hmeanA : Probability.avg (fun A : peelSetType (α := Fin (c + 1))
        (a := Fin.last c) κ =>
          (Probability.avg (peeledRestriction hsum A F) - Cfun A) ^ 2) ≤ L * D)
    (hglobal : Probability.avg (fun A : peelSetType (α := Fin (c + 1))
        (a := Fin.last c) κ =>
          (Probability.avg (peeledRestriction hsum A F) - C) ^ 2) ≤ K * (L * D)) :
    Probability.avg (fun A : peelSetType (α := Fin (c + 1))
        (a := Fin.last c) κ => Probability.avg (fun w =>
          (peeledRestriction hsum A F w - C) ^ 2)) ≤
      (6 * L + 4 * K * L) * D := by
  classical
  let : Nonempty (Multislice m (c + 1) κ) := Multislice.nonempty hsum
  let u0 : Multislice m (c + 1) κ := Classical.choice (Multislice.nonempty hsum)
  let A0 : Finset (Fin m) := Finset.univ.filter (fun j => u0.val j = Fin.last c)
  have hAcard : A0.card = κ (Fin.last c) := by
    simpa [A0] using u0.property (Fin.last c)
  have hA0 : A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard (κ (Fin.last c)) := by
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩
  let : Nonempty (peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :=
    ⟨⟨A0, hA0⟩⟩
  have hredsum : ∑ i : Fin c, lowerColorWeights κ i =
      m - κ (Fin.last c) := lowerColorWeights_sum hsum
  let : Nonempty (Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :=
    Multislice.nonempty hredsum
  let q : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ →
      Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ) → ℝ :=
    fun A w => peeledRestriction hsum A F w
  have hpoint (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ)
      (w : Multislice (m - κ (Fin.last c)) c (lowerColorWeights κ)) :
      (q A w - C) ^ 2 ≤
        2 * (q A w - Cfun A) ^ 2 + 2 * (Cfun A - C) ^ 2 := by
    nlinarith [sq_nonneg ((q A w - Cfun A) - (Cfun A - C))]
  have hinner (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :
      Probability.avg (fun w => (q A w - C) ^ 2) ≤
        2 * Probability.avg (fun w => (q A w - Cfun A) ^ 2) +
          2 * (Cfun A - C) ^ 2 := by
    have havg := Probability.avg_le_avg (fun w => hpoint A w)
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left, Probability.avg_const] at havg
    exact havg
  have hcdiff (A : peelSetType (α := Fin (c + 1)) (a := Fin.last c) κ) :
      (Cfun A - C) ^ 2 ≤
        2 * (Probability.avg (q A) - Cfun A) ^ 2 +
          2 * (Probability.avg (q A) - C) ^ 2 := by
    nlinarith [sq_nonneg ((Probability.avg (q A) - Cfun A) +
      (Probability.avg (q A) - C))]
  have hcdiffAvg : Probability.avg (fun A : peelSetType
      (α := Fin (c + 1)) (a := Fin.last c) κ => (Cfun A - C) ^ 2) ≤
      2 * (L * D) + 2 * (K * (L * D)) := by
    have havg := Probability.avg_le_avg hcdiff
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at havg
    exact havg.trans (add_le_add
      (mul_le_mul_of_nonneg_left hmeanA (by norm_num))
      (mul_le_mul_of_nonneg_left hglobal (by norm_num)))
  have havg := Probability.avg_le_avg hinner
  rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at havg
  have hupper :
      2 * (L * D) + 2 * (2 * (L * D) + 2 * (K * (L * D))) ≤
        (6 * L + 4 * K * L) * D := by
    ring_nf
    exact le_rfl
  have hstep : Probability.avg (fun A : peelSetType
      (α := Fin (c + 1)) (a := Fin.last c) κ => Probability.avg (fun w =>
        (q A w - C) ^ 2)) ≤
      2 * (L * D) + 2 * (2 * (L * D) + 2 * (K * (L * D))) := by
    exact havg.trans (add_le_add
      (mul_le_mul_of_nonneg_left hpiece (by norm_num))
      (mul_le_mul_of_nonneg_left hcdiffAvg (by norm_num)))
  simpa [q] using hstep.trans hupper

/-- The balance hypotheses give the pair and four-coordinate event masses used by the two
coefficient-isolation steps.  The subtraction by one in a repeated colour is why the induction
threshold also includes `2 / ρ < n`. -/
lemma balanced_pair_mass_lower {n c : ℕ} {κ : Fin c → ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hn : 1 < n) (hbal : IsBalanced n c κ ρ)
    (i1 i2 : Fin c) :
    ρ ^ 2 ≤ (κ i1 : ℝ) * (κ i2 : ℝ) /
      ((n : ℝ) * (n - 1 : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by positivity
  have hn1R : 0 < (n - 1 : ℝ) := by
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    linarith
  have hden : 0 < (n : ℝ) * (n - 1 : ℝ) := mul_pos hnR hn1R
  have hρn : 0 ≤ ρ * (n : ℝ) := by positivity
  have hprod : (ρ * (n : ℝ)) * (ρ * (n : ℝ)) ≤
      (κ i1 : ℝ) * (κ i2 : ℝ) := by
    exact (mul_le_mul_of_nonneg_left (hbal i2) hρn).trans
      (mul_le_mul_of_nonneg_right (hbal i1) (by positivity))
  have hscale : ρ ^ 2 * ((n : ℝ) * (n - 1 : ℝ)) ≤
      ρ ^ 2 * ((n : ℝ) * (n : ℝ)) := by
    apply mul_le_mul_of_nonneg_left
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    · exact sq_nonneg ρ
  apply (le_div_iff₀ hden).2
  calc
    ρ ^ 2 * ((n : ℝ) * (n - 1 : ℝ)) ≤
        ρ ^ 2 * ((n : ℝ) * (n : ℝ)) := hscale
    _ = (ρ * (n : ℝ)) * (ρ * (n : ℝ)) := by ring
    _ ≤ (κ i1 : ℝ) * (κ i2 : ℝ) := hprod

lemma balanced_four_mass_lower {n d : ℕ} {κ : Fin (d + 1) → ℕ} {ρ : ℝ}
    (hρ : 0 < ρ) (hn4 : 4 ≤ n) (hnrho : 2 / ρ < (n : ℝ))
    (hbal : IsBalanced n (d + 1) κ ρ) (i1 i2 : Fin d) :
    ρ ^ 4 / 4 ≤
      (if i1 = i2 then
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
          ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))
       else
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) *
            (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
          ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))) := by
  have hnR : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hnpos : 0 < (n : ℝ) := by linarith
  have hnrho : 2 < ρ * (n : ℝ) := by
    have := (div_lt_iff₀ hρ).mp hnrho
    nlinarith
  have hsub (i : Fin (d + 1)) :
      ρ * (n : ℝ) / 2 ≤ ((κ i - 1 : ℕ) : ℝ) := by
    have hbalR : ρ * (n : ℝ) ≤ (κ i : ℝ) := hbal i
    have hκ : 2 < (κ i : ℝ) := lt_of_lt_of_le hnrho hbalR
    have hκone : 1 ≤ κ i := by exact_mod_cast (show (1 : ℝ) ≤ κ i by linarith)
    rw [Nat.cast_sub hκone]
    nlinarith [hbalR]
  have hbase (i : Fin (d + 1)) : ρ * (n : ℝ) ≤ (κ i : ℝ) := hbal i
  have hn1pos : 0 < (n : ℝ) - 1 := by linarith
  have hn2pos : 0 < (n : ℝ) - 2 := by linarith
  have hn3pos : 0 < (n : ℝ) - 3 := by linarith
  have hdenpos : 0 < (n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ) := by
    exact mul_pos (mul_pos (mul_pos hnpos hn1pos) hn2pos) hn3pos
  have hden_le :
      (n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ) ≤ (n : ℝ) ^ 4 := by
    have h1 : (n : ℝ) * (n - 1 : ℝ) ≤ (n : ℝ) * (n : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) ≤
        (n : ℝ) * (n : ℝ) * (n : ℝ) := by
      calc
        _ ≤ ((n : ℝ) * (n : ℝ)) * (n - 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
        _ ≤ ((n : ℝ) * (n : ℝ)) * (n : ℝ) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      _ ≤ ((n : ℝ) * (n : ℝ) * (n : ℝ)) * (n - 3 : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ ((n : ℝ) * (n : ℝ) * (n : ℝ)) * (n : ℝ) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (n : ℝ) ^ 4 := by ring
  by_cases hi : i1 = i2
  · subst i2
    have hnum : (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) *
        (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) ≤
        (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
          (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) := by
      calc
        _ ≤ (κ i1.castSucc : ℝ) * (ρ * (n : ℝ) / 2) *
            (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) := by
          have h := mul_le_mul_of_nonneg_right (hbase i1.castSucc)
            (show 0 ≤ (ρ * (n : ℝ) / 2) * (ρ * (n : ℝ)) *
              (ρ * (n : ℝ) / 2) by positivity)
          simpa [mul_assoc] using h
        _ ≤ (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) := by
          have h := mul_le_mul_of_nonneg_right (hsub i1.castSucc)
            (show 0 ≤ (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) by positivity)
          have h' := mul_le_mul_of_nonneg_left h (by positivity :
            0 ≤ (κ i1.castSucc : ℝ))
          simpa [mul_assoc] using h'
        _ ≤ (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
            (κ (Fin.last d) : ℝ) * (ρ * (n : ℝ) / 2) := by
          have h := mul_le_mul_of_nonneg_right (hbase (Fin.last d))
            (show 0 ≤ ρ * (n : ℝ) / 2 by positivity)
          have h' := mul_le_mul_of_nonneg_left h (by positivity :
            0 ≤ (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ))
          simpa [mul_assoc] using h'
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (hsub (Fin.last d)) (by positivity :
            0 ≤ (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
              (κ (Fin.last d) : ℝ))
          simpa [mul_assoc] using h
    simp only [ite_true]
    change ρ ^ 4 / 4 ≤
      ((κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
        (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ)) /
        ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))
    apply (le_div_iff₀ hdenpos).2
    calc
      (ρ ^ 4 / 4) * ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ)) ≤
          (ρ ^ 4 / 4) * (n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) *
          (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) := by ring
      _ ≤ _ := hnum
  · have hnum : (ρ * (n : ℝ)) * (ρ * (n : ℝ)) *
        (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) ≤
        (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) *
          (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) := by
      calc
        _ ≤ (κ i1.castSucc : ℝ) * (ρ * (n : ℝ)) *
            (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) := by
          have h := mul_le_mul_of_nonneg_right (hbase i1.castSucc)
            (show 0 ≤ (ρ * (n : ℝ)) * (ρ * (n : ℝ)) *
              (ρ * (n : ℝ) / 2) by positivity)
          simpa [mul_assoc] using h
        _ ≤ (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) *
            (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) := by
          have h := mul_le_mul_of_nonneg_right (hbase i2.castSucc)
            (show 0 ≤ (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) by positivity)
          have h' := mul_le_mul_of_nonneg_left h (by positivity :
            0 ≤ (κ i1.castSucc : ℝ))
          simpa [mul_assoc] using h'
        _ ≤ (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) *
            (κ (Fin.last d) : ℝ) * (ρ * (n : ℝ) / 2) := by
          have h := mul_le_mul_of_nonneg_right (hbase (Fin.last d))
            (show 0 ≤ ρ * (n : ℝ) / 2 by positivity)
          have h' := mul_le_mul_of_nonneg_left h (by positivity :
            0 ≤ (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ))
          simpa [mul_assoc] using h'
        _ ≤ _ := by
          have h := mul_le_mul_of_nonneg_left (hsub (Fin.last d)) (by positivity :
            0 ≤ (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) *
              (κ (Fin.last d) : ℝ))
          simpa [mul_assoc] using h
    simp only [ite_eq_right hi]
    change ρ ^ 4 / 4 ≤
      ((κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) *
        (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ)) /
        ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))
    apply (le_div_iff₀ hdenpos).2
    calc
      (ρ ^ 4 / 4) * ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ)) ≤
          (ρ ^ 4 / 4) * (n : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ (ρ * (n : ℝ)) * (ρ * (n : ℝ)) *
          (ρ * (n : ℝ)) * (ρ * (n : ℝ) / 2) := by ring_nf; nlinarith
      _ ≤ _ := hnum

/-! ## Theorem 3.2, the `c = 2` base case (Filmus 2016) -/

/-- **Theorem 3.2** (Filmus, *Friedgut–Kalai–Naor theorem for slices of the Boolean cube*,
[Fil16b]). If `f : U_{k,n-k} → \{0,1\}` satisfies `‖f^{>1}‖² = ε` with `2 ≤ k ≤ n/2`, then `f` or
`1 - f` is `O(ε)`-close to `max_{i ∈ S} x_{i1}` for some `S ⊆ [n]` of size at most
`max(1, O(√ε / (k/n)))`.

The theorem is stated with the explicit coefficient vector which Filmus's proof uses
throughout. -/
theorem fkn_slice_filmus_coefficients :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k → 2 ≤ k → 2 * k ≤ n →
        ∀ (f : Multislice n 2 κ → ℝ) (coeff : Fin n → ℝ) (ε : ℝ), IsBooleanFun f →
          Probability.avg (fun u => (f u -
            ∑ j : Fin n, coeff j * coordIndicator j 1 u) ^ 2) ≤ ε →
          ∃ (S : Finset (Fin n)) (flip : Bool),
            (S.card : ℝ) ≤ max 1 (K * Real.sqrt ε / ((k : ℝ) / (n : ℝ))) ∧
            Probability.avg (fun u => ((if flip then 1 - f u else f u) - orIndicator S u) ^ 2) ≤ K * ε := by
  classical
  obtain ⟨Ksmall, hKsmall, hsmallError⟩ := filmus_small_error_or_approximation
  obtain ⟨K₀, hK₀, hsigned⟩ := filmus_large_error_signed_difference
  let K : ℝ := 642 + Ksmall + 10000000000 * K₀
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox
  have hkPos : 0 < k := by omega
  have hkn' : k ≤ n := by omega
  have hkHalf : k ≤ n / 2 := by omega
  have hnPos : 0 < n := hkPos.trans_le hkn'
  have hp : 0 < (k : ℝ) / (n : ℝ) := by positivity
  let e := binaryMultisliceEquivSlice hκ0 hκ1
  let : Nonempty (Slice n k) := Fintype.card_pos_iff.mp (by
    rw [Slice.card]
    exact Nat.choose_pos hkn')
  let : Nonempty (Multislice n 2 κ) := ⟨e.symm (Classical.choice inferInstance)⟩
  have hε : 0 ≤ ε :=
    (Probability.avg_nonneg (fun u => sq_nonneg (f u -
      ∑ i : Fin n, coeff i * coordIndicator i 1 u))).trans happrox
  have htrivial (hlarge : 1 ≤ K * ε) :
      ∃ (S : Finset (Fin n)) (flip : Bool),
        (S.card : ℝ) ≤ max 1 (K * Real.sqrt ε / ((k : ℝ) / (n : ℝ))) ∧
        Probability.avg (fun u =>
          ((if flip then 1 - f u else f u) - orIndicator S u) ^ 2) ≤ K * ε := by
    refine ⟨∅, false, ?_, ?_⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact le_trans (by norm_num) (le_max_left _ _)
    · have hpoint (u : Multislice n 2 κ) :
          (f u - orIndicator (∅ : Finset (Fin n)) u) ^ 2 ≤ 1 := by
        rcases hf u with hzero | hone
        · simp [orIndicator, hzero]
        · simp [orIndicator, hone]
      have havg := Probability.avg_le_avg hpoint
      rw [Probability.avg_const] at havg
      simpa only [Bool.false_eq_true, ↓reduceIte] using havg.trans hlarge
  by_cases hsmall : ε < ((k : ℝ) / (n : ℝ)) / 128
  · obtain ⟨S, flip, hS, herror⟩ :=
      hsmallError n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox hsmall
    have hKsmallLe : Ksmall ≤ K := by
      dsimp [K]
      nlinarith
    refine ⟨S, flip, ?_, ?_⟩
    · apply hS.trans
      apply max_le_max le_rfl
      apply div_le_div_of_nonneg_right _ hp.le
      exact mul_le_mul_of_nonneg_right hKsmallLe (Real.sqrt_nonneg ε)
    · exact herror.trans (mul_le_mul_of_nonneg_right hKsmallLe hε)
  · have hlargeError : ((k : ℝ) / (n : ℝ)) / 128 ≤ ε := le_of_not_gt hsmall
    by_cases hkFifth : 5 * k ≤ n
    · by_cases hrounding : 200000 * (K₀ * ε) ≤ (1 / 50000 : ℝ)
      · obtain ⟨Splus, Sminus, m, hdisjoint, _hproduct, hsignedApprox⟩ :=
          hsigned n k κ hκ0 hκ1 hk hkn f coeff ε hf happrox
        let fslice : Slice n k → ℝ := fun T => f (e.symm T)
        have hfslice (T : Slice n k) : fslice T = 0 ∨ fslice T = 1 := hf (e.symm T)
        have hsum (S : Finset (Fin n)) (T : Slice n k) :
            (∑ i ∈ S, coordIndicator i 1 (e.symm T)) = ((T.val ∩ S).card : ℝ) := by
          calc
            (∑ i ∈ S, coordIndicator i 1 (e.symm T)) =
                ∑ i ∈ S, Slice.coordIndicator i T := by
              apply Finset.sum_congr rfl
              intro i _
              unfold e
              simp [binaryMultisliceEquivSlice, coordIndicator, Slice.coordIndicator]
            _ = ((T.val ∩ S).card : ℝ) := by
              rw [Finset.inter_comm]
              simp [Slice.coordIndicator]
        have hsignedSlice : Probability.avg (fun T : Slice n k =>
            (fslice T - (((T.val ∩ Splus).card : ℝ) -
              ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) ≤ K₀ * ε := by
          calc
            _ = Probability.avg (fun T : Slice n k => (f (e.symm T) -
                (((∑ i ∈ Splus, coordIndicator i 1 (e.symm T)) -
                  ∑ i ∈ Sminus, coordIndicator i 1 (e.symm T)) + m)) ^ 2) := by
              apply congrArg Probability.avg
              funext T
              rw [hsum Splus T, hsum Sminus T]
            _ = Probability.avg (fun u : Multislice n 2 κ => (f u -
                (((∑ i ∈ Splus, coordIndicator i 1 u) -
                  ∑ i ∈ Sminus, coordIndicator i 1 u) + m)) ^ 2) := by
              simpa only using Probability.avg_equiv e.symm (fun u : Multislice n 2 κ => (f u -
                (((∑ i ∈ Splus, coordIndicator i 1 u) -
                  ∑ i ∈ Sminus, coordIndicator i 1 u) + m)) ^ 2)
            _ ≤ K₀ * ε := hsignedApprox
        have hγ : 0 ≤ K₀ * ε := mul_nonneg hK₀.le hε
        have hrootConstant : Real.sqrt (79139840 * K₀) ≤ K := by
          have hsqrt : Real.sqrt (79139840 * K₀) ≤ 1 + 79139840 * K₀ := by
            apply (Real.sqrt_le_iff).2
            constructor
            · positivity
            · nlinarith [sq_nonneg (79139840 * K₀)]
          apply hsqrt.trans
          dsimp [K]
          nlinarith
        have hsizeScale :
            Real.sqrt (79139840 * (K₀ * ε)) / ((k : ℝ) / (n : ℝ)) ≤
              K * Real.sqrt ε / ((k : ℝ) / (n : ℝ)) := by
          apply div_le_div_of_nonneg_right _ hp.le
          rw [show 79139840 * (K₀ * ε) = (79139840 * K₀) * ε by ring,
            Real.sqrt_mul (by positivity : 0 ≤ 79139840 * K₀)]
          exact mul_le_mul_of_nonneg_right hrootConstant (Real.sqrt_nonneg ε)
        have herrorScale : 1351362 * (K₀ * ε) ≤ K * ε := by
          rw [show 1351362 * (K₀ * ε) = (1351362 * K₀) * ε by ring]
          apply mul_le_mul_of_nonneg_right _ hε
          dsimp [K]
          nlinarith
        have hroundEndpoint : ∀ (splus sminus : Finset (Fin n)),
            Disjoint splus sminus → sminus.card ≤ splus.card →
            ∀ (g : Slice n k → ℝ), (∀ T, g T = 0 ∨ g T = 1) → ∀ a : ℝ,
            Probability.avg (fun T =>
              (g T - (((T.val ∩ splus).card : ℝ) -
                ((T.val ∩ sminus).card : ℝ) + a)) ^ 2) ≤
                K₀ * ε →
            ∃ (S : Finset (Fin n)) (flip : Bool),
              (S.card : ℝ) ≤ max 1
                (Real.sqrt (79139840 * (K₀ * ε)) / ((k : ℝ) / (n : ℝ))) ∧
              Probability.avg (fun T =>
                ((if flip then 1 - g T else g T) - sliceOrIndicator S T) ^ 2) ≤
                  1351362 * (K₀ * ε) := by
          intro splus sminus hdis hle g hg a happ
          by_cases hPsmall : splus.card ≤ (n - sminus.card) / 2
          · exact filmus_caseOne_or_approximation hk hkHalf hkFifth splus sminus
              hdis hle hPsmall g hg a (K₀ * ε) hrounding happ
          · obtain ⟨S, flip, hS, herror⟩ :=
              filmus_caseTwo_or_approximation hk hkHalf hkFifth splus sminus hdis hle
                (by omega) g hg a (K₀ * ε) hrounding happ
            exact ⟨S, flip, hS, herror.trans (by nlinarith)⟩
        by_cases horient : Sminus.card ≤ Splus.card
        · obtain ⟨S, flip, hS, herror⟩ :=
            hroundEndpoint Splus Sminus hdisjoint horient fslice hfslice m hsignedSlice
          refine ⟨S, flip, hS.trans (max_le_max le_rfl hsizeScale), ?_⟩
          calc
            Probability.avg (fun u : Multislice n 2 κ =>
                ((if flip then 1 - f u else f u) - orIndicator S u) ^ 2) =
                Probability.avg (fun T : Slice n k =>
                  ((if flip then 1 - fslice T else fslice T) - sliceOrIndicator S T) ^ 2) := by
              rw [← Probability.avg_equiv e.symm]
              apply congrArg Probability.avg
              funext T
              rw [orIndicator_binaryEquiv hκ0 hκ1]
            _ ≤ 1351362 * (K₀ * ε) := herror
            _ ≤ K * ε := herrorScale
        · have hswap : Splus.card ≤ Sminus.card := by omega
          let fneg : Slice n k → ℝ := fun T => 1 - fslice T
          have hfneg (T : Slice n k) : fneg T = 0 ∨ fneg T = 1 := by
            rcases hfslice T with hzero | hone
            · right
              simp [fneg, hzero]
            · left
              simp [fneg, hone]
          have hnegativeApprox : Probability.avg (fun T : Slice n k =>
              (fneg T - (((T.val ∩ Sminus).card : ℝ) -
                ((T.val ∩ Splus).card : ℝ) + (1 - m))) ^ 2) ≤ K₀ * ε := by
            calc
              _ = Probability.avg (fun T : Slice n k =>
                  (fslice T - (((T.val ∩ Splus).card : ℝ) -
                    ((T.val ∩ Sminus).card : ℝ) + m)) ^ 2) := by
                apply congrArg Probability.avg
                funext T
                dsimp [fneg]
                ring
              _ ≤ K₀ * ε := hsignedSlice
          obtain ⟨S, flip, hS, herror⟩ :=
            hroundEndpoint Sminus Splus hdisjoint.symm hswap fneg hfneg (1 - m) hnegativeApprox
          cases flip
          · refine ⟨S, true, hS.trans (max_le_max le_rfl hsizeScale), ?_⟩
            calc
              Probability.avg (fun u : Multislice n 2 κ =>
                  ((1 - f u) - orIndicator S u) ^ 2) =
                  Probability.avg (fun T : Slice n k =>
                    (fneg T - sliceOrIndicator S T) ^ 2) := by
                rw [← Probability.avg_equiv e.symm]
                apply congrArg Probability.avg
                funext T
                rw [orIndicator_binaryEquiv hκ0 hκ1]
              _ ≤ 1351362 * (K₀ * ε) := by simpa using herror
              _ ≤ K * ε := herrorScale
          · refine ⟨S, false, hS.trans (max_le_max le_rfl hsizeScale), ?_⟩
            calc
              Probability.avg (fun u : Multislice n 2 κ =>
                  (f u - orIndicator S u) ^ 2) =
                  Probability.avg (fun T : Slice n k =>
                    ((1 - fneg T) - sliceOrIndicator S T) ^ 2) := by
                rw [← Probability.avg_equiv e.symm]
                apply congrArg Probability.avg
                funext T
                rw [orIndicator_binaryEquiv hκ0 hκ1]
                dsimp [fneg, fslice]
                ring
              _ ≤ 1351362 * (K₀ * ε) := by simpa using herror
              _ ≤ K * ε := herrorScale
      · have hthreshold : (1 / 50000 : ℝ) < 200000 * (K₀ * ε) := lt_of_not_ge hrounding
        have hKlarge : 10000000000 * K₀ ≤ K := by
          dsimp [K]
          nlinarith
        have hscaled := mul_le_mul_of_nonneg_right hKlarge hε
        have hone : 1 < (10000000000 * K₀) * ε := by nlinarith
        exact htrivial (le_of_lt (hone.trans_le hscaled))
    · have hnFifth : n < 5 * k := by omega
      have hnFifthReal : (n : ℝ) < 5 * (k : ℝ) := by exact_mod_cast hnFifth
      have hpFifth : (1 / 5 : ℝ) < (k : ℝ) / (n : ℝ) := by
        rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) (by positivity : (0 : ℝ) < n)]
        nlinarith
      have hKlarge : 640 ≤ K := by
        dsimp [K]
        nlinarith
      have hscaled := mul_le_mul_of_nonneg_right hKlarge hε
      have hone : 1 < 640 * ε := by nlinarith
      exact htrivial (le_of_lt (hone.trans_le hscaled))

/-- Filmus's coefficient theorem in the invariant form taking an arbitrary explicit degree-one
approximant. -/
theorem fkn_slice_filmus_of_approximation :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k → 2 ≤ k → 2 * k ≤ n →
        ∀ (f ell : Multislice n 2 κ → ℝ) (ε : ℝ), IsBooleanFun f → IsDegreeOne ell →
          Probability.avg (fun u => (f u - ell u) ^ 2) ≤ ε →
          ∃ (S : Finset (Fin n)) (flip : Bool),
            (S.card : ℝ) ≤ max 1 (K * Real.sqrt ε / ((k : ℝ) / (n : ℝ))) ∧
            Probability.avg (fun u => ((if flip then 1 - f u else f u) - orIndicator S u) ^ 2) ≤ K * ε := by
  obtain ⟨K, hK, hcoeffTheorem⟩ := fkn_slice_filmus_coefficients
  refine ⟨K, hK, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn f ell ε hf hell happ
  obtain ⟨coeff, hcoeff⟩ := binary_degreeOne_coefficients ell hell hκ1 (by omega)
  apply hcoeffTheorem n k κ hκ0 hκ1 hk hkn f coeff ε hf
  simpa only [hcoeff] using happ

/-- **Theorem 3.2**, obtained from Filmus's explicit-approximant theorem by taking the
orthogonal degree-one projection. -/
theorem fkn_slice_filmus :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k → 2 ≤ k → 2 * k ≤ n →
        ∀ (f : Multislice n 2 κ → ℝ) (ε : ℝ), IsBooleanFun f →
          degreeOneResidualSq n 2 κ f = ε →
          ∃ (S : Finset (Fin n)) (flip : Bool),
            (S.card : ℝ) ≤ max 1 (K * Real.sqrt ε / ((k : ℝ) / (n : ℝ))) ∧
            Probability.avg (fun u => ((if flip then 1 - f u else f u) - orIndicator S u) ^ 2) ≤ K * ε := by
  obtain ⟨K, hK, hslice⟩ := fkn_slice_filmus_of_approximation
  refine ⟨K, hK, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn f ε hf hres
  apply hslice n k κ hκ0 hκ1 hk hkn f (degreeOneProjection n 2 κ f) ε hf
  · exact isDegreeOne_degreeOneProjection n 2 κ f
  · rw [← hres]
    exact le_rfl

/-- The binary base case of the multislice induction, in the orientation where the colour-1
density is at most one half. The opposite orientation follows by swapping the two colours
(`fkn_multislice_binary_base`). -/
theorem fkn_multislice_binary_base_oriented (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k →
        2 ≤ k → 2 * k ≤ n → ρ ≤ (k : ℝ) / (n : ℝ) →
        ∀ (f : Multislice n 2 κ → ℝ) (ε : ℝ), IsDegreeOne f →
          Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε →
          ∃ g : Multislice n 2 κ → ℝ, IsBooleanDictator g ∧
            Probability.avg (fun u => (f u - g u) ^ 2) ≤ K * ε := by
  obtain ⟨Kslice, hKslice, hslice⟩ := fkn_slice_filmus
  let K : ℝ := 4 + 2 * Kslice + Kslice ^ 2 / (2 * ρ ^ 2)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro n k κ hκ0 hκ1 hk hkn hρk f ε hf herror
  have hkn' : k ≤ n := by omega
  have hnPos : 0 < n := by omega
  have hp : 0 < (k : ℝ) / (n : ℝ) := by positivity
  have hκsum : ∑ i : Fin 2, κ i = n := by
    rw [Fin.sum_univ_two, hκ0, hκ1]
    omega
  let : Nonempty (Multislice n 2 κ) := Multislice.nonempty hκsum
  have hε : 0 ≤ ε := by
    exact (Probability.avg_nonneg (fun u : Multislice n 2 κ =>
      sq_nonneg (distToSet (f u) ({0, 1} : Finset ℝ)))).trans_eq herror
  let F : Multislice n 2 κ → ℝ := fun u => if f u ≤ 1 / 2 then 0 else 1
  have hFbool : IsBooleanFun F := by
    intro u
    dsimp [F]
    split_ifs <;> simp
  have hround : Probability.avg (fun u => (F u - f u) ^ 2) = ε := by
    calc
      Probability.avg (fun u => (F u - f u) ^ 2) =
          Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) := by
        apply congrArg Probability.avg
        funext u
        rw [distToSet_zero_one_sq]
        dsimp [F]
        split_ifs <;> ring
      _ = ε := herror
  have hres : degreeOneResidualSq n 2 κ F ≤ ε := by
    calc
      degreeOneResidualSq n 2 κ F ≤ Probability.avg (fun u => (F u - f u) ^ 2) :=
      degreeOneResidualSq_le n 2 κ F f hf
      _ = ε := hround
  let εF : ℝ := degreeOneResidualSq n 2 κ F
  obtain ⟨S, flip, hScard, hFapprox⟩ :=
    hslice n k κ hκ0 hκ1 hk hkn F εF hFbool rfl
  have hεF : 0 ≤ εF := by
    dsimp [εF, degreeOneResidualSq]
    exact Probability.avg_nonneg (fun u => sq_nonneg _)
  have hFapprox' : Probability.avg (fun u =>
      ((if flip then 1 - F u else F u) -
        orIndicator S u) ^ 2) ≤ Kslice * ε := by
    exact hFapprox.trans (mul_le_mul_of_nonneg_left hres hKslice.le)
  by_cases hSsmall : S.card ≤ 1
  · let g : Multislice n 2 κ → ℝ := fun u =>
      if flip then 1 - orIndicator S u else orIndicator S u
    have hgdict : IsDictator g := by
      by_cases hSempty : S.card = 0
      · have hS : S = ∅ := Finset.card_eq_zero.mp hSempty
        cases flip
        · exact Or.inl ⟨0, by funext u; simp [g, hS, orIndicator]⟩
        · exact Or.inl ⟨1, by funext u; simp [g, hS, orIndicator]⟩
      · obtain ⟨j, hjS⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        cases flip
        · refine Or.inr ⟨j, (fun i => if i = 1 then 1 else 0), ?_⟩
          funext u
          have hval : u.val j = 0 ∨ u.val j = 1 := by omega
          rcases hval with hval | hval <;> simp [g, orIndicator, hjS, hval]
        · refine Or.inr ⟨j, (fun i => if i = 1 then 0 else 1), ?_⟩
          funext u
          have hval : u.val j = 0 ∨ u.val j = 1 := by omega
          rcases hval with hval | hval <;> simp [g, orIndicator, hjS, hval]
    have hgbool : IsBooleanFun g := by
      intro u
      dsimp [g]
      by_cases hflip : flip
      · by_cases h : ∃ i ∈ S, u.val i = 1
        · simp [hflip, orIndicator, h]
        · simp [hflip, orIndicator, h]
      · by_cases h : ∃ i ∈ S, u.val i = 1
        · simp [hflip, orIndicator, h]
        · simp [hflip, orIndicator, h]
    refine ⟨g, ⟨hgdict, hgbool⟩, ?_⟩
    have hpoint (u : Multislice n 2 κ) :
        (f u - g u) ^ 2 ≤
          2 * (F u - f u) ^ 2 +
            2 * ((if flip then 1 - F u else F u) - orIndicator S u) ^ 2 := by
      have haux (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
        nlinarith [sq_nonneg (x - y)]
      dsimp [g]
      by_cases hflip : flip
      · simp [hflip]
        calc
          (f u - (1 - orIndicator S u)) ^ 2 =
              ((F u - f u) + ((1 - F u) - orIndicator S u)) ^ 2 := by ring
          _ ≤ 2 * (F u - f u) ^ 2 +
              2 * ((1 - F u) - orIndicator S u) ^ 2 := haux _ _
      · simp [hflip]
        calc
          (f u - orIndicator S u) ^ 2 =
              ((F u - f u) + (orIndicator S u - F u)) ^ 2 := by ring
          _ ≤ 2 * (F u - f u) ^ 2 +
              2 * (orIndicator S u - F u) ^ 2 := haux _ _
          _ = 2 * (F u - f u) ^ 2 +
              2 * (F u - orIndicator S u) ^ 2 := by ring
    have havg := Probability.avg_le_avg hpoint
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left] at havg
    have havg' : 2 * Probability.avg (fun u => (F u - f u) ^ 2) +
        2 * Probability.avg (fun u =>
          ((if flip then 1 - F u else F u) - orIndicator S u) ^ 2) ≤
        2 * ε + 2 * (Kslice * ε) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_of_eq hround) (by norm_num))
        (mul_le_mul_of_nonneg_left hFapprox' (by norm_num))
    have hfrac : 0 ≤ Kslice ^ 2 / (2 * ρ ^ 2) := by
      exact div_nonneg (sq_nonneg Kslice) (by positivity)
    have hfracε : 0 ≤ (Kslice ^ 2 / (2 * ρ ^ 2)) * ε :=
      mul_nonneg hfrac hε
    exact (havg.trans havg').trans (by
      dsimp [K]
      nlinarith [hfracε, hε])
  · have hScard' : 2 ≤ S.card := by omega
    have hratio : (2 : ℝ) ≤ Kslice * Real.sqrt εF / ((k : ℝ) / (n : ℝ)) := by
      have hScardReal : (2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hScard'
      have hmax : (2 : ℝ) ≤
          max 1 (Kslice * Real.sqrt εF / ((k : ℝ) / (n : ℝ))) :=
        hScardReal.trans hScard
      rcases (le_max_iff.mp hmax) with h | h
      · linarith
      · exact h
    have hmul : 2 * ρ ≤ Kslice * Real.sqrt εF := by
      have hratio' := (le_div_iff₀ hp).mp hratio
      nlinarith
    have hsq : 4 * ρ ^ 2 ≤ Kslice ^ 2 * ε := by
      have hmul' := mul_self_le_mul_self (by positivity : 0 ≤ 2 * ρ) hmul
      have hsqrt : (Real.sqrt εF) ^ 2 = εF := Real.sq_sqrt hεF
      nlinarith [hmul', hsqrt,
        mul_le_mul_of_nonneg_left hres (sq_nonneg Kslice)]
    have hpoint (u : Multislice n 2 κ) :
        (f u) ^ 2 ≤ 2 * (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2 + 2 := by
      rw [distToSet_zero_one_sq]
      split_ifs with hu
      · nlinarith
      · nlinarith [sq_nonneg (f u - 2)]
    have havg := Probability.avg_le_avg hpoint
    rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_const, herror] at havg
    refine ⟨fun _ => 0, ?_, ?_⟩
    · exact ⟨Or.inl ⟨0, rfl⟩, by intro u; simp⟩
    · have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have hKbound : 2 * ε + 2 ≤ K * ε := by
        have hratioK : 2 ≤ (Kslice ^ 2 / (2 * ρ ^ 2)) * ε := by
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ (by positivity : 0 < 2 * ρ ^ 2)).2
          nlinarith [hsq]
        dsimp [K]
        nlinarith [hratioK, hε]
      simpa using havg.trans hKbound

/-- The transposition of the two colours of `Fin 2`, used to transport the binary base case to the
opposite orientation. -/
def binaryColorSwap : Equiv.Perm (Fin 2) := Equiv.swap 0 1

/-- The binary weight vector with its two entries swapped. -/
def binaryColorSwapWeights (κ : Fin 2 → ℕ) : Fin 2 → ℕ :=
  fun i => κ (binaryColorSwap i)

theorem binaryColorSwap_involutive (i : Fin 2) :
    binaryColorSwap (binaryColorSwap i) = i := by
  fin_cases i <;> simp [binaryColorSwap]

/-- Swapping the two colours is an equivalence between the binary multislices of weights `κ` and
`binaryColorSwapWeights κ`. -/
def binaryColorSwapEquiv {n : ℕ} {κ : Fin 2 → ℕ} :
    Multislice n 2 κ ≃ Multislice n 2 (binaryColorSwapWeights κ) where
  toFun u :=
    ⟨fun j => binaryColorSwap (u.val j), by
      intro i
      have hfilter :
          Finset.univ.filter (fun j : Fin n => binaryColorSwap (u.val j) = i) =
            Finset.univ.filter (fun j : Fin n => u.val j = binaryColorSwap i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have h' := congrArg binaryColorSwap h
          rw [binaryColorSwap_involutive] at h'
          exact h'
        · intro h
          have h' := congrArg binaryColorSwap h
          rw [binaryColorSwap_involutive] at h'
          exact h'
      rw [hfilter, u.property (binaryColorSwap i)]
      rfl⟩
  invFun v :=
    ⟨fun j => binaryColorSwap (v.val j), by
      intro i
      have hfilter :
          Finset.univ.filter (fun j : Fin n => binaryColorSwap (v.val j) = i) =
            Finset.univ.filter (fun j : Fin n => v.val j = binaryColorSwap i) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          have h' := congrArg binaryColorSwap h
          rw [binaryColorSwap_involutive] at h'
          exact h'
        · intro h
          have h' := congrArg binaryColorSwap h
          rw [binaryColorSwap_involutive] at h'
          exact h'
      rw [hfilter, v.property (binaryColorSwap i)]
      change κ (binaryColorSwap (binaryColorSwap i)) = κ i
      rw [binaryColorSwap_involutive]⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    change binaryColorSwap (binaryColorSwap (u.val j)) = u.val j
    rw [binaryColorSwap_involutive]
  right_inv v := by
    apply Subtype.ext
    funext j
    change binaryColorSwap (binaryColorSwap (v.val j)) = v.val j
    rw [binaryColorSwap_involutive]

theorem binaryColorSwap_coordIndicator {n : ℕ} {κ : Fin 2 → ℕ}
    (j : Fin n) (i : Fin 2) (v : Multislice n 2 (binaryColorSwapWeights κ)) :
    coordIndicator j i ((binaryColorSwapEquiv (κ := κ)).symm v) =
      coordIndicator j (binaryColorSwap i) v := by
  change (if binaryColorSwap (v.val j) = i then 1 else 0) =
    (if v.val j = binaryColorSwap i then 1 else 0)
  by_cases h : binaryColorSwap (v.val j) = i
  · have h' := congrArg binaryColorSwap h
    rw [binaryColorSwap_involutive] at h'
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬ v.val j = binaryColorSwap i := by
      intro h'
      apply h
      have h'' := congrArg binaryColorSwap h'
      rw [binaryColorSwap_involutive] at h''
      exact h''
    rw [ite_eq_right h, ite_eq_right h']

theorem binaryColorSwap_isDegreeOne {n : ℕ} {κ : Fin 2 → ℕ}
    (f : Multislice n 2 κ → ℝ) (hf : IsDegreeOne f) :
    IsDegreeOne (fun v : Multislice n 2 (binaryColorSwapWeights κ) =>
      f ((binaryColorSwapEquiv (κ := κ)).symm v)) := by
  rcases hf with ⟨c0, a, hfa⟩
  refine ⟨c0, fun j i => a j (binaryColorSwap i), ?_⟩
  funext v
  calc
    f ((binaryColorSwapEquiv (κ := κ)).symm v) =
        c0 + ∑ j : Fin n, ∑ i : Fin 2,
          a j i * coordIndicator j i ((binaryColorSwapEquiv (κ := κ)).symm v) :=
      congrFun hfa ((binaryColorSwapEquiv (κ := κ)).symm v)
    _ = c0 + ∑ j : Fin n, ∑ i : Fin 2,
          a j i * coordIndicator j (binaryColorSwap i) v := by
      apply congrArg (fun z : ℝ => c0 + z)
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [binaryColorSwap_coordIndicator]
    _ = c0 + ∑ j : Fin n, ∑ i : Fin 2,
          (a j (binaryColorSwap i)) * coordIndicator j i v := by
      apply congrArg (fun z : ℝ => c0 + z)
      apply Finset.sum_congr rfl
      intro j hj
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [binaryColorSwap]
      ring

theorem binaryColorSwap_avg_dist {n : ℕ} {κ : Fin 2 → ℕ}
    (f : Multislice n 2 κ → ℝ) :
    Probability.avg (fun v : Multislice n 2 (binaryColorSwapWeights κ) =>
      (distToSet (f ((binaryColorSwapEquiv (κ := κ)).symm v)) ({0, 1} : Finset ℝ)) ^ 2) =
      Probability.avg (fun u : Multislice n 2 κ =>
        (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) := by
  simpa only using
    (Probability.avg_equiv (binaryColorSwapEquiv (κ := κ)).symm
      (fun u : Multislice n 2 κ =>
        (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2))

theorem binaryColorSwap_pullback_isBooleanDictator {n : ℕ} {κ : Fin 2 → ℕ}
    (g : Multislice n 2 (binaryColorSwapWeights κ) → ℝ)
    (hg : IsBooleanDictator g) :
    IsBooleanDictator (fun u : Multislice n 2 κ =>
      g ((binaryColorSwapEquiv (κ := κ)) u)) := by
  rcases hg with ⟨hgdict, hgbool⟩
  constructor
  · rcases hgdict with ⟨v, hv⟩ | ⟨j, h, hj⟩
    · exact Or.inl ⟨v, by funext u; simp [hv]⟩
    · exact Or.inr ⟨j, (fun i => h (binaryColorSwap i)), by
        funext u
        change g ((binaryColorSwapEquiv (κ := κ)) u) =
          h (binaryColorSwap (u.val j))
        have hEq := congrFun hj ((binaryColorSwapEquiv (κ := κ)) u)
        change g ((binaryColorSwapEquiv (κ := κ)) u) =
          h (binaryColorSwap (u.val j)) at hEq
        exact hEq⟩
  · intro u
    exact hgbool ((binaryColorSwapEquiv (κ := κ)) u)

/-- The binary base case in both orientations. When `κ 1 > n/2`, the colour swap reduces to
`fkn_multislice_binary_base_oriented`, where colour `1` is the smaller class. -/
theorem fkn_multislice_binary_base (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (n k : ℕ) (κ : Fin 2 → ℕ), κ 0 = n - k → κ 1 = k →
        2 ≤ k → 2 ≤ n - k → ρ ≤ (k : ℝ) / (n : ℝ) →
        ρ ≤ ((n - k : ℕ) : ℝ) / (n : ℝ) →
        ∀ (f : Multislice n 2 κ → ℝ) (ε : ℝ), IsDegreeOne f →
          Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε →
          ∃ g : Multislice n 2 κ → ℝ, IsBooleanDictator g ∧
            Probability.avg (fun u => (f u - g u) ^ 2) ≤ K * ε := by
  obtain ⟨K, hK, horiented⟩ := fkn_multislice_binary_base_oriented ρ hρ
  refine ⟨K, hK, ?_⟩
  intro n k κ hκ0 hκ1 hk hk0 hρk hρ0 f ε hf herror
  by_cases hhalf : 2 * k ≤ n
  · exact horiented n k κ hκ0 hκ1 hk hhalf hρk f ε hf herror
  · let f' : Multislice n 2 (binaryColorSwapWeights κ) → ℝ := fun v =>
      f ((binaryColorSwapEquiv (κ := κ)).symm v)
    have hκswap0 : binaryColorSwapWeights κ 0 = n - (n - k) := by
      simp [binaryColorSwapWeights, binaryColorSwap, hκ1]
      omega
    have hκswap1 : binaryColorSwapWeights κ 1 = n - k := by
      simp [binaryColorSwapWeights, binaryColorSwap, hκ0]
    have hk' : 2 ≤ n - k := hk0
    have hkn' : 2 * (n - k) ≤ n := by omega
    have hf' : IsDegreeOne f' := by
      simpa [f'] using binaryColorSwap_isDegreeOne f hf
    have herror' :
        Probability.avg (fun v => (distToSet (f' v) ({0, 1} : Finset ℝ)) ^ 2) = ε := by
      simpa [f'] using (binaryColorSwap_avg_dist f).trans herror
    obtain ⟨g', hg', hbound'⟩ :=
      horiented n (n - k) (binaryColorSwapWeights κ) hκswap0 hκswap1 hk' hkn' hρ0
        f' ε hf' herror'
    let g : Multislice n 2 κ → ℝ := fun u =>
      g' ((binaryColorSwapEquiv (κ := κ)) u)
    refine ⟨g, binaryColorSwap_pullback_isBooleanDictator g' hg', ?_⟩
    calc
      Probability.avg (fun u => (f u - g u) ^ 2) =
          Probability.avg (fun u =>
            (f u - g' ((binaryColorSwapEquiv (κ := κ)) u)) ^ 2) := by
        rfl
      _ = Probability.avg (fun v : Multislice n 2 (binaryColorSwapWeights κ) =>
          (f ((binaryColorSwapEquiv (κ := κ)).symm v) - g' v) ^ 2) := by
        symm
        simpa only [Equiv.apply_symm_apply] using
          (Probability.avg_equiv (binaryColorSwapEquiv (κ := κ)).symm
            (fun u : Multislice n 2 κ =>
              (f u - g' ((binaryColorSwapEquiv (κ := κ)) u)) ^ 2))
      _ ≤ K * ε := by simpa [f'] using hbound'

/-- The two-colour base of the colour induction (the case `c = 2` of Theorem 3.1).  The threshold
`2 / ρ < n` only ensures that the two prescribed fibres are in the range of the slice theorem; all
remaining hypotheses come from `IsBalanced`. -/
theorem fkn_multislice_induction_base (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧
      ∀ (n : ℕ) (κ : Fin 2 → ℕ), N ≤ n →
        (∑ i : Fin 2, κ i = n) → IsBalanced n 2 κ ρ →
        ∀ (f : Multislice n 2 κ → ℝ) (ε : ℝ), IsDegreeOne f →
          Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε →
          ∃ g : Multislice n 2 κ → ℝ, IsBooleanDictator g ∧
            Probability.avg (fun u => (f u - g u) ^ 2) ≤ K * ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ρ)
  obtain ⟨K, hK, hbase⟩ := fkn_multislice_binary_base ρ hρ
  refine ⟨N, K, hK, ?_⟩
  intro n κ hn hsum hbal f ε hf herr
  have hnreal : (2 / ρ : ℝ) < (n : ℝ) := by
    have hNN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact lt_of_lt_of_le hN hNN
  have hnpos : 0 < n := by
    have hnr : (0 : ℝ) < (n : ℝ) := by
      have hfrac : (0 : ℝ) < 2 / ρ := by positivity
      linarith
    exact_mod_cast hnr
  have hκtwo : ∀ i : Fin 2, 2 ≤ κ i := by
    intro i
    have hi := hbal i
    have hmul : (2 : ℝ) < (n : ℝ) * ρ := by
      have hmul' := (div_lt_iff₀ hρ).mp hnreal
      nlinarith
    have hi2 : (2 : ℝ) < (κ i : ℝ) := by
      nlinarith [hi, hmul]
    have hnat : (2 : ℕ) < κ i := by exact_mod_cast hi2
    omega
  have hk0 : κ 0 = n - κ 1 := by
    have hs := hsum
    rw [Fin.sum_univ_two] at hs
    omega
  have hk0' : 2 ≤ n - κ 1 := by
    calc
      2 ≤ κ 0 := hκtwo 0
      _ = n - κ 1 := hk0
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hr1 : ρ ≤ (κ 1 : ℝ) / (n : ℝ) := by
    apply (le_div_iff₀ hnr).2
    simpa [mul_comm] using hbal 1
  have hr0 : ρ ≤ ((n - κ 1 : ℕ) : ℝ) / (n : ℝ) := by
    apply (le_div_iff₀ hnr).2
    rw [← hk0]
    simpa [mul_comm] using hbal 0
  exact hbase n (κ 1) κ hk0 rfl (hκtwo 1) hk0' hr1 hr0 f ε hf herr

set_option maxHeartbeats 1000000 in
/-- The inductive step of Theorem 3.1 (§3.2): if the theorem holds for `d ≥ 2` colours and
balance `ρ / 2`, with threshold `N₀` and constant `K₀`, then it holds for `d + 1` colours and
balance `ρ`. -/
theorem fkn_multislice_induction_step (d : ℕ) (hd : 2 ≤ d) (ρ : ℝ) (hρ : 0 < ρ)
    (N₀ : ℕ) (K₀ : ℝ) (hK₀ : 0 < K₀)
    (hprev : ∀ (n : ℕ) (κ : Fin d → ℕ), N₀ ≤ n →
      (∑ i : Fin d, κ i = n) → IsBalanced n d κ (ρ / 2) →
      ∀ (f : Multislice n d κ → ℝ) (ε : ℝ), IsDegreeOne f →
        Probability.avg (fun u => distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε →
        ∃ g : Multislice n d κ → ℝ, IsBooleanDictator g ∧
          Probability.avg (fun u => (f u - g u) ^ 2) ≤ K₀ * ε) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧
      ∀ (n : ℕ) (κ : Fin (d + 1) → ℕ), N ≤ n →
        (∑ i : Fin (d + 1), κ i = n) → IsBalanced n (d + 1) κ ρ →
        ∀ (f : Multislice n (d + 1) κ → ℝ) (ε : ℝ), IsDegreeOne f →
          Probability.avg (fun u => distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) = ε →
          ∃ g : Multislice n (d + 1) κ → ℝ, IsBooleanDictator g ∧
            Probability.avg (fun u => (f u - g u) ^ 2) ≤ K * ε := by
  obtain ⟨K₂, hK₂, hbin⟩ := fkn_multislice_binary_base (ρ / 2) (by positivity)
  let δ₀ : ℝ := min (1 / 256) (ρ ^ 2 / (128 * (K₀ + 1)))
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    apply lt_min
    · norm_num
    · positivity
  have hδ₀small : δ₀ ≤ 1 / 256 := by
    dsimp [δ₀]
    exact min_le_left _ _
  have hcut : (32 + 8 * K₀) * δ₀ < (ρ / 2) ^ 2 := by
    have hδpart : δ₀ ≤ ρ ^ 2 / (128 * (K₀ + 1)) := by
      dsimp [δ₀]
      exact min_le_right _ _
    have hden : 0 < 128 * (K₀ + 1) := by positivity
    have hKineq : 32 + 8 * K₀ < 32 * (K₀ + 1) := by nlinarith
    have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    have hnonneg : 0 ≤ δ₀ := hδ₀.le
    have hbound : (32 + 8 * K₀) * δ₀ < ρ ^ 2 / 4 := by
      calc
        _ < (32 * (K₀ + 1)) * δ₀ :=
          mul_lt_mul_of_pos_right hKineq hδ₀
        _ ≤ (32 * (K₀ + 1)) * (ρ ^ 2 / (128 * (K₀ + 1))) :=
          mul_le_mul_of_nonneg_left hδpart (by positivity)
        _ = ρ ^ 2 / 4 := by field_simp; ring
    convert hbound using 1; ring
  let L : ℝ := max K₀ (2 + 2 / δ₀)
  have hL : 0 < L := by
    dsimp [L]
    exact lt_max_of_lt_right (by positivity)
  let ε₀ : ℝ := min
      (min (min (ρ ^ 2 / 4096)
        (min (ρ ^ 4 / 256) (ρ ^ 3 / (128 * (K₀ + 1) * (L + 1)))))
        (ρ ^ 3 / (128 * (K₂ + 1) * (L + 1))))
      (δ₀ * ρ ^ 2 / 4)
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]
    apply lt_min
    · apply lt_min
      · apply lt_min
        · positivity
        · apply lt_min <;> positivity
      · positivity
    · positivity
  have hε₀a : ε₀ ≤ ρ ^ 2 / 4096 := by
    dsimp [ε₀]
    exact le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _) (min_le_left _ _))
  have hε₀b : ε₀ ≤ ρ ^ 4 / 256 := by
    dsimp [ε₀]
    exact le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hε₀c : ε₀ ≤ ρ ^ 3 / (128 * (K₀ + 1) * (L + 1)) := by
    dsimp [ε₀]
    exact le_trans (min_le_left _ _)
      (le_trans (min_le_left _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hε₀e : ε₀ ≤ ρ ^ 3 / (128 * (K₂ + 1) * (L + 1)) := by
    dsimp [ε₀]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₀d : ε₀ ≤ δ₀ * ρ ^ 2 / 4 := by
    dsimp [ε₀]
    exact min_le_right _ _
  let M : ℝ := 6 * L + 4 * K₂ * L
  let K : ℝ := max (2 + 2 / ε₀) M
  have hK : 0 < K := by
    dsimp [K]
    exact lt_max_of_lt_left (by positivity)
  let R : ℝ := max (N₀ + 1 : ℕ)
      (max 4 (max (2 / ρ) (max (2 ^ d : ℕ) (N₀ / ρ))))
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨N, K, hK, ?_⟩
  intro n κ hn hsum hbal f ε hf herror
  have hNle : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hRlt : R < (n : ℝ) := lt_of_lt_of_le hN hNle
  have h4R : (4 : ℝ) ≤ R := by
    dsimp [R]
    calc
      (4 : ℝ) ≤ max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ))) := le_max_left _ _
      _ ≤ max ((N₀ + 1 : ℕ) : ℝ) (max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ)))) :=
        le_max_right _ _
  have hn4 : 4 ≤ n := by
    have : (4 : ℝ) < (n : ℝ) := lt_of_le_of_lt h4R hRlt
    exact_mod_cast (le_of_lt this)
  have hN0R : ((N₀ + 1 : ℕ) : ℝ) ≤ R := by
    dsimp [R]
    exact le_max_left _ _
  have hnN0 : N₀ + 1 ≤ n := by
    have : ((N₀ + 1 : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt hN0R hRlt
    exact_mod_cast (le_of_lt this)
  have hpowR : ((2 ^ d : ℕ) : ℝ) ≤ R := by
    dsimp [R]
    calc
      ((2 ^ d : ℕ) : ℝ) ≤ max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ) := le_max_left _ _
      _ ≤ max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ)) := le_max_right _ _
      _ ≤ max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ))) := le_max_right _ _
      _ ≤ max ((N₀ + 1 : ℕ) : ℝ) (max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ)))) :=
        le_max_right _ _
  have hpow : 2 ^ d < n := by
    have : ((2 ^ d : ℕ) : ℝ) < (n : ℝ) := lt_of_le_of_lt hpowR hRlt
    exact_mod_cast this
  have hρR : 2 / ρ ≤ R := by
    dsimp [R]
    calc
      2 / ρ ≤ max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ)) := le_max_left _ _
      _ ≤ max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ))) := le_max_right _ _
      _ ≤ max ((N₀ + 1 : ℕ) : ℝ) (max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ)))) :=
        le_max_right _ _
  have hnrho : 2 / ρ < (n : ℝ) := lt_of_le_of_lt hρR hRlt
  have hN0rhoR : (N₀ / ρ : ℝ) ≤ R := by
    dsimp [R]
    calc
      (N₀ : ℝ) / ρ ≤ max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ) := le_max_right _ _
      _ ≤ max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ)) := le_max_right _ _
      _ ≤ max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ))) := le_max_right _ _
      _ ≤ max ((N₀ + 1 : ℕ) : ℝ) (max (4 : ℝ) (max (2 / ρ : ℝ) (max ((2 ^ d : ℕ) : ℝ) ((N₀ : ℝ) / ρ)))) :=
        le_max_right _ _
  have hN0rho : (N₀ / ρ : ℝ) < (n : ℝ) := lt_of_le_of_lt hN0rhoR hRlt
  have hε : 0 ≤ ε := by
    let : Nonempty (Multislice n (d + 1) κ) := Multislice.nonempty hsum
    exact (Probability.avg_nonneg (fun u : Multislice n (d + 1) κ =>
      sq_nonneg (distToSet (f u) ({0, 1} : Finset ℝ)))).trans_eq herror
  have hnpos : 0 < n := by omega
  have hpos : ∀ i : Fin (d + 1), 0 < κ i := by
    intro i
    have hi0 : κ i ≠ 0 := by
      intro hi
      have hbi := hbal i
      rw [hi] at hbi
      norm_num at hbi
      have : 0 < ρ * (n : ℝ) := by positivity
      linarith
    exact Nat.pos_of_ne_zero hi0
  have hpos2 : ∀ i : Fin (d + 1), 2 ≤ κ i := by
    intro i
    have hnrho' : 2 < ρ * (n : ℝ) := by
      have h := (div_lt_iff₀ hρ).mp hnrho
      nlinarith
    have hi : 2 < (κ i : ℝ) := lt_of_lt_of_le hnrho' (hbal i)
    exact_mod_cast (le_of_lt hi)
  have hredsum : ∑ i : Fin d, lowerColorWeights κ i =
      n - κ (Fin.last d) := lowerColorWeights_sum hsum
  let i0 : Fin d := ⟨0, by omega⟩
  have hκle : κ i0.castSucc ≤ n - κ (Fin.last d) := by
    have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)))
      (f := lowerColorWeights κ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    have h' : κ i0.castSucc ≤ ∑ x : Fin d, lowerColorWeights κ x := by
      simpa [lowerColorWeights] using h
    exact h'.trans_eq hredsum
  have hN0ltR : (N₀ : ℝ) < ρ * (n : ℝ) := by
    have h := (div_lt_iff₀ hρ).mp hN0rho
    nlinarith
  have hN0ltLower : (N₀ : ℝ) < ((n - κ (Fin.last d) : ℕ) : ℝ) := by
    have hκleR : (κ i0.castSucc : ℝ) ≤ ((n - κ (Fin.last d) : ℕ) : ℝ) := by
      exact_mod_cast hκle
    have hbi := hbal i0.castSucc
    nlinarith
  have hN0lower : N₀ ≤ n - κ (Fin.last d) := by
    have hN0ltNat : N₀ < n - κ (Fin.last d) := by exact_mod_cast hN0ltLower
    exact Nat.le_of_lt hN0ltNat
  have hmlower : 1 < n - κ (Fin.last d) := by
    have hi : 2 ≤ κ i0.castSucc := hpos2 i0.castSucc
    omega
  by_cases hlarge : ε₀ ≤ ε
  · obtain ⟨g, hg, hge⟩ := fkn_multislice_large_error_branch hsum f ε ε₀ hε₀ herror hlarge
    refine ⟨g, hg, ?_⟩
    exact hge.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε)
  · have hεsmall : ε < ε₀ := lt_of_not_ge hlarge
    obtain ⟨a0, a, hfa⟩ := hf
    let coeff : Fin n → Fin d → ℝ := fun j i =>
      a j i.castSucc - a j (Fin.last d)
    let δpair : ℝ := 4 * ε / ρ ^ 2
    have hρsq : 0 < ρ ^ 2 := sq_pos_of_pos hρ
    have hδpair : 0 ≤ δpair := by
      dsimp [δpair]
      positivity
    have hδpairLe : δpair ≤ δ₀ := by
      dsimp [δpair]
      apply (div_le_iff₀ hρsq).2
      nlinarith [hεsmall, hε₀d]
    have hδpairSmall : δpair ≤ 1 / 256 := by
      dsimp [δpair]
      apply (div_le_iff₀ hρsq).2
      nlinarith [hεsmall, hε₀a]
    have hpair : ∀ (i : Fin d) (j1 j2 : Fin n), j1 ≠ j2 →
        distToSet (coeff j1 i - coeff j2 i)
          ({0, -1, 1} : Finset ℝ) ^ 2 ≤ δpair := by
      intro i j1 j2 hj
      have hrect := coefficientRectangle_dist_bound_general (by omega : 1 < n) hsum hpos f ε herror
        a0 a hfa j1 j2 hj i.castSucc (Fin.last d) (Fin.castSucc_ne_last i)
      have hprob := balanced_pair_mass_lower hρ (by omega) hbal
        i.castSucc (Fin.last d)
      have hdiv : 4 * ε /
          ((κ i.castSucc : ℝ) * (κ (Fin.last d) : ℝ) /
            ((n : ℝ) * (n - 1 : ℝ))) ≤ 4 * ε / ρ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) hρsq hprob
      change distToSet
        (a j1 i.castSucc - a j1 (Fin.last d) -
          (a j2 i.castSucc - a j2 (Fin.last d)))
        ({0, -1, 1} : Finset ℝ) ^ 2 ≤ 4 * ε / ρ ^ 2
      have heq : a j1 i.castSucc - a j1 (Fin.last d) -
          (a j2 i.castSucc - a j2 (Fin.last d)) =
          a j1 i.castSucc - a j1 (Fin.last d) - a j2 i.castSucc +
            a j2 (Fin.last d) := by ring
      rw [heq]
      exact hrect.trans hdiv
    obtain ⟨base, hrowsDist⟩ :=
      coefficient_rows_two_cluster hnpos coeff δpair hδpair hpair
    obtain ⟨pattern, hrowsCoeff⟩ :=
      coefficient_rows_midpoint_pattern coeff base δpair hrowsDist
    have hrows : ∀ (j : Fin n) (i : Fin d),
        (a j i.castSucc - a j (Fin.last d) - base i -
          (if pattern j i then (1 : ℝ) else 0)) ^ 2 ≤ δpair := by
      intro j i
      simpa [coeff] using hrowsCoeff j i
    have hsmallPattern : ∀ i1 i2 : Fin d, 8 * ε <
        (if h : i1 = i2 then
          (κ i1.castSucc : ℝ) * ((κ i1.castSucc - 1 : ℕ) : ℝ) *
              (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
            ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))
         else
          (κ i1.castSucc : ℝ) * (κ i2.castSucc : ℝ) *
              (κ (Fin.last d) : ℝ) * ((κ (Fin.last d) - 1 : ℕ) : ℝ) /
            ((n : ℝ) * (n - 1 : ℝ) * (n - 2 : ℝ) * (n - 3 : ℝ))) := by
      intro i1 i2
      have hfour := balanced_four_mass_lower hρ hn4 hnrho hbal i1 i2
      have hleft : 8 * ε < ρ ^ 4 / 4 := by
        nlinarith [hεsmall, hε₀b]
      exact hleft.trans_le hfour
    obtain ⟨v0, j10, j20, hj0, hj10, hj20⟩ :=
      coefficient_pattern_repeated hpow pattern
    obtain ⟨v, j1, j2, hj, hj1, hj2, hall⟩ :=
      coefficient_pattern_all_but_one_general hn4 hsum hpos2 f ε herror
        a0 a hfa base pattern δpair hrows hδpairSmall
        ⟨v0, j10, j20, hj0, hj10, hj20⟩ hsmallPattern
    obtain ⟨p, hpatternRest⟩ : ∃ p : Fin n, ∀ j, j ≠ p → pattern j = v := by
      by_cases hallAll : ∀ j : Fin n, pattern j = v
      · refine ⟨⟨0, hnpos⟩, ?_⟩
        intro j hjp
        exact hallAll j
      · push Not at hallAll
        rcases hallAll with ⟨p, hp⟩
        refine ⟨p, ?_⟩
        intro j hjp
        by_contra hjv
        apply hjp
        exact (hall p j hp hjv).symm
    let m : ℕ := n - 1
    have hmplus : m + 1 = n := by
      dsimp [m]
      omega
    let castFin := Fin.castOrderIso hmplus
    let eCast := multisliceCastEquiv (κ := κ) hmplus
    let p' : Fin (m + 1) := castFin.symm p
    let f' : Multislice (m + 1) (d + 1) κ → ℝ := fun u => f (eCast u)
    let a' : Fin (m + 1) → Fin (d + 1) → ℝ := fun j i => a (castFin j) i
    let pattern' : Fin (m + 1) → Fin d → Bool := fun j i => pattern (castFin j) i
    have hsum' : ∑ x : Fin (d + 1), κ x = m + 1 := by
      dsimp [m]
      omega
    have herror' : Probability.avg (fun u : Multislice (m + 1) (d + 1) κ =>
        distToSet (f' u) ({0, 1} : Finset ℝ) ^ 2) = ε := by
      have he := Probability.avg_equiv eCast
        (fun u : Multislice n (d + 1) κ =>
          distToSet (f u) ({0, 1} : Finset ℝ) ^ 2)
      simpa [f'] using he.trans herror
    have hrepr' : f' = fun u => a0 + ∑ j : Fin (m + 1),
        ∑ i : Fin (d + 1), a' j i * coordIndicator j i u := by
      funext u
      change f (eCast u) = _
      rw [hfa]
      change a0 + ∑ j : Fin n, ∑ i : Fin (d + 1), a j i *
          coordIndicator j i (eCast u) =
        a0 + ∑ j : Fin (m + 1), ∑ i : Fin (d + 1),
          a' j i * coordIndicator j i u
      have hs := castFin.sum_comp
        (fun j : Fin n => ∑ i : Fin (d + 1), a j i *
          coordIndicator j i (eCast u))
      have hs' : (∑ j : Fin n, ∑ i : Fin (d + 1), a j i *
          coordIndicator j i (eCast u)) =
          ∑ j : Fin (m + 1), ∑ i : Fin (d + 1),
            a' j i * coordIndicator j i u := by
        symm
        rw [← hs]
        apply Finset.sum_congr rfl
        intro j hj'
        apply Finset.sum_congr rfl
        intro i hi'
        rfl
      rw [hs']
    have hrows' : ∀ (j : Fin (m + 1)) (i : Fin d),
        (a' j i.castSucc - a' j (Fin.last d) - base i -
          (if pattern' j i then (1 : ℝ) else 0)) ^ 2 ≤ δpair := by
      intro j i
      simpa [a', pattern', castFin] using hrows (castFin j) i
    have hpatternRest' : ∀ (j : Fin (m + 1)), j ≠ p' → pattern' j = v := by
      intro j hj
      apply hpatternRest
      intro h
      apply hj
      exact congrArg castFin.symm h
    let κI : (I : Fin (d + 1)) → Fin (d + 1) → ℕ := fun I =>
      inductionReducedWeights κ I
    have hsumI : ∀ I : Fin (d + 1), ∑ x : Fin (d + 1), κI I x = m := by
      intro I
      dsimp [κI]
      exact inductionReducedWeights_sum hsum' hpos I
    have hposI : ∀ I : Fin (d + 1), ∀ x : Fin (d + 1), 0 < κI I x := by
      intro I x
      dsimp [κI, inductionReducedWeights]
      by_cases hxi : x = I
      · simp [hxi]
        have hx2 := hpos2 I
        omega
      · simp [hxi]
        exact hpos x
    have hbalI : ∀ I : Fin (d + 1), IsBalanced (m + 1) (d + 1) (κI I) (ρ / 2) := by
      intro I x
      dsimp [κI, inductionReducedWeights]
      by_cases hxi : x = I
      · rw [ite_eq_left hxi]
        have hbx := hbal x
        have hxpos := hpos x
        have hκone : 1 ≤ κ x := by omega
        have hnrho' : 2 < ρ * (n : ℝ) := by
          have h := (div_lt_iff₀ hρ).mp hnrho
          nlinarith
        rw [Nat.cast_sub hκone]
        rw [hmplus]
        nlinarith [hbx, hnrho']
      · rw [ite_eq_right hxi]
        simp only [Nat.sub_zero]
        have hbx := hbal x
        have hnR : 0 ≤ (n : ℝ) := by positivity
        rw [hmplus]
        nlinarith [hbx, hρ, hnR]
    have hN0ltNat : N₀ < n - κ (Fin.last d) := by
      exact_mod_cast hN0ltLower
    have hN0minus : N₀ ≤ n - 1 - κ (Fin.last d) := by omega
    have hN0I : ∀ I : Fin (d + 1), N₀ ≤ m - κI I (Fin.last d) := by
      intro I
      dsimp [κI, m, inductionReducedWeights]
      by_cases hIlast : Fin.last d = I
      · subst I
        simp
        have hlastpos : 1 ≤ κ (Fin.last d) := by
          have h := hpos (Fin.last d)
          omega
        have heq : n - 1 - (κ (Fin.last d) - 1) = n - κ (Fin.last d) := by
          omega
        rw [heq]
        exact hN0lower
      · simp [hIlast]
        exact hN0minus
    have hmI : ∀ I : Fin (d + 1), 1 < m - κI I (Fin.last d) := by
      intro I
      let q : Fin d := if I = i0.castSucc then ⟨1, by omega⟩ else i0
      have hqne : q ≠ i0 ∨ I ≠ i0.castSucc := by
        by_cases hI : I = i0.castSucc
        · left
          have h10 : (⟨1, by omega⟩ : Fin d) ≠ i0 := by
            intro h
            have hv := congrArg Fin.val h
            norm_num at hv
          simpa [q, hI] using h10
        · right
          exact hI
      have hqbig : 2 ≤ κI I q.castSucc := by
        dsimp [q, κI, inductionReducedWeights]
        by_cases hI : I = i0.castSucc
        · have hne : (⟨1, by omega⟩ : Fin d).castSucc ≠ I := by
            intro h
            have h' : (⟨1, by omega⟩ : Fin d) = i0 :=
              Fin.castSucc_injective d (by simpa [hI] using h)
            have hv := congrArg Fin.val h'
            norm_num at hv
          simp [hI]
          exact hpos2 (⟨1, by omega⟩ : Fin d).castSucc
        · have hI' : i0.castSucc ≠ I := Ne.symm hI
          simp [hI, hI']
          exact hpos2 i0.castSucc
      have hqsum : κI I q.castSucc ≤ ∑ x : Fin d, κI I x.castSucc := by
        have hs := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)))
          (f := fun x : Fin d => κI I x.castSucc)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
        simpa using hs
      have hsumlower : ∑ x : Fin d, κI I x.castSucc = m - κI I (Fin.last d) := by
        simpa [lowerColorWeights] using lowerColorWeights_sum (hsumI I)
      omega
    have hsumLowerI : ∀ I : Fin (d + 1),
        ∑ x : Fin d, lowerColorWeights (κI I) x =
          m - κI I (Fin.last d) := by
      intro I
      exact lowerColorWeights_sum (hsumI I)
    have hposLowerI : ∀ I : Fin (d + 1), ∀ x : Fin d,
        0 < lowerColorWeights (κI I) x := by
      intro I x
      dsimp [lowerColorWeights]
      exact hposI I x.castSucc
    have hbalLowerI : ∀ I : Fin (d + 1),
        IsBalanced (m - κI I (Fin.last d)) d
          (lowerColorWeights (κI I)) (ρ / 2) := by
      intro I x
      have hbi := hbalI I x.castSucc
      have hle : κI I (Fin.last d) ≤ m := by
        have hs := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (d + 1))))
          (f := κI I) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (Fin.last d))
        rw [hsumI I] at hs
        exact hs
      dsimp [lowerColorWeights]
      have hsize : (m - κI I (Fin.last d) : ℕ) ≤ m + 1 := by omega
      have hsizeR : ((m - κI I (Fin.last d) : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hsize
      have hnonneg : 0 ≤ ρ / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsizeR hnonneg
      have hbi' : ρ / 2 * ((m + 1 : ℕ) : ℝ) ≤ (κI I x.castSucc : ℝ) := by
        simpa using hbi
      have htarget : ρ / 2 * ((m - κI I (Fin.last d) : ℕ) : ℝ) ≤
          (κI I x.castSucc : ℝ) := hmul.trans hbi'
      simpa [Nat.cast_sub hle] using htarget
    have happlyI : ∀ I : Fin (d + 1),
        ∀ (q : Multislice (m - κI I (Fin.last d)) d
            (lowerColorWeights (κI I)) → ℝ) (e : ℝ), IsDegreeOne q →
        Probability.avg (fun u => distToSet (q u) ({0, 1} : Finset ℝ) ^ 2) = e →
        ∃ g : Multislice (m - κI I (Fin.last d)) d
            (lowerColorWeights (κI I)) → ℝ,
          IsBooleanDictator g ∧
            Probability.avg (fun u => (q u - g u) ^ 2) ≤ K₀ * e := by
      intro I q e hq hqe
      exact hprev (m - κI I (Fin.last d)) (lowerColorWeights (κI I))
        (hN0I I) (hsumLowerI I) (hbalLowerI I) q e hq hqe
    let FI : (I : Fin (d + 1)) →
        Multislice m (d + 1) (κI I) → ℝ := fun I w =>
      f' (fixedColorExtension p' I (hpos I) w)
    let aI0 : (I : Fin (d + 1)) → ℝ := fun I => a0 + a' p' I
    let aI : (I : Fin (d + 1)) → Fin m → Fin (d + 1) → ℝ := fun I q i =>
      a' (p'.succAbove q) i
    let patternI : (I : Fin (d + 1)) → Fin m → Fin d → Bool := fun I q i =>
      pattern' (p'.succAbove q) i
    have hreprI : ∀ I : Fin (d + 1), FI I = fun w =>
        aI0 I + ∑ q : Fin m, ∑ i : Fin (d + 1),
          aI I q i * coordIndicator q i w := by
      intro I
      have h := fixedColorRestriction_affine_formula p' I (hpos I)
        f' a0 a' hrepr'
      simpa [FI, aI0, aI] using h
    have hrowsI : ∀ I : Fin (d + 1), ∀ q : Fin m, ∀ i : Fin d,
        (aI I q i.castSucc - aI I q (Fin.last d) - base i -
          (if patternI I q i then (1 : ℝ) else 0)) ^ 2 ≤ δpair := by
      intro I q i
      have hpat := hpatternRest' (p'.succAbove q) (Fin.succAbove_ne p' q)
      simpa [aI, patternI, hpat] using hrows' (p'.succAbove q) i
    have hbalParentI : ∀ I : Fin (d + 1),
        IsBalanced m (d + 1) (κI I) (ρ / 2) := by
      intro I i
      have hbi := hbalI I i
      have hsize : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by norm_num
      have hnonneg : 0 ≤ ρ / 2 := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsize hnonneg
      have hbi' : ρ / 2 * ((m + 1 : ℕ) : ℝ) ≤ (κI I i : ℝ) := by
        simpa using hbi
      have htarget : ρ / 2 * (m : ℝ) ≤ (κI I i : ℝ) := hmul.trans hbi'
      simpa using htarget
    have hcutI : 2 * (16 * δ₀) + 8 * K₀ * δ₀ < (ρ / 2) ^ 2 := by
      convert hcut using 1; ring
    have hpieceI : ∀ I : Fin (d + 1), ∀ A : peelSetType
        (α := Fin (d + 1)) (a := Fin.last d) (κI I),
        ∃ C : ℝ, (C = 0 ∨ C = 1) ∧
          Probability.avg (fun w =>
            (peeledRestriction (hsumI I) A (FI I) w - C) ^ 2) ≤
            L * Probability.avg (fun w =>
              distToSet (peeledRestriction (hsumI I) A (FI I) w)
                ({0, 1} : Finset ℝ) ^ 2) ∧
          (Probability.avg (peeledRestriction (hsumI I) A (FI I)) - C) ^ 2 ≤
            L * Probability.avg (fun w =>
              distToSet (peeledRestriction (hsumI I) A (FI I) w)
                ({0, 1} : Finset ℝ) ^ 2) := by
      intro I A
      have hA : ∀ j, j ∉ A.1 → patternI I j = v := by
        intro j hj
        exact hpatternRest' (p'.succAbove j)
          (by exact (Fin.succAbove_ne p' j))
      have hq : IsDegreeOne (peeledRestriction (hsumI I) A (FI I)) :=
        peeledRestriction_isDegreeOne (hsumI I) A (FI I)
          ⟨aI0 I, aI I, hreprI I⟩
      have hinf : ∀ x y : Fin (m - κI I (Fin.last d)),
          pairInfluence x y (peeledRestriction (hsumI I) A (FI I)) ≤
            16 * δpair :=
        peeledRestriction_pairInfluence_le (hsumI I) A (FI I) (aI0 I) (aI I)
          (hreprI I) base (patternI I) δpair hδpair v (hrowsI I) hA
      have hcut' : 2 * (16 * δpair) + 8 * K₀ * δ₀ < (ρ / 2) ^ 2 := by
        calc
          2 * (16 * δpair) + 8 * K₀ * δ₀ ≤
              2 * (16 * δ₀) + 8 * K₀ * δ₀ := by
                gcongr
          _ < (ρ / 2) ^ 2 := hcutI
      simpa [L] using
        (fkn_constant_piece_with_cutoff (hc := by omega) (hρ := by positivity)
          (hn := hmI I) (hsum := hsumLowerI I) (hpos := hposLowerI I)
          (hbal := hbalLowerI I) (hK := hK₀) (hδ₀ := hδ₀)
          (happly := happlyI I) (q := peeledRestriction (hsumI I) A (FI I))
          hq (by rfl) hinf hcut')
    let D : (I : Fin (d + 1)) → ℝ := fun I =>
      Probability.avg (fun A : peelSetType (α := Fin (d + 1)) (a := Fin.last d) (κI I) =>
        Probability.avg (fun w =>
          distToSet (peeledRestriction (hsumI I) A (FI I) w)
            ({0, 1} : Finset ℝ) ^ 2))
    have haggI : ∀ I : Fin (d + 1), ∃ Cfun :
        peelSetType (α := Fin (d + 1)) (a := Fin.last d) (κI I) → ℝ,
        (∀ A, Cfun A = 0 ∨ Cfun A = 1) ∧
        Probability.avg (fun A => Probability.avg (fun w =>
          (peeledRestriction (hsumI I) A (FI I) w - Cfun A) ^ 2)) ≤
          L * D I ∧
        Probability.avg (fun A =>
          (Probability.avg (peeledRestriction (hsumI I) A (FI I)) - Cfun A) ^ 2) ≤
          L * D I := by
      intro I
      obtain ⟨Cfun, hC, hpieceAgg, hmeanAgg⟩ :=
        avg_peel_constant_piece (hsumI I) (FI I) L (hpieceI I)
      refine ⟨Cfun, hC, ?_, ?_⟩
      · simpa [D] using hpieceAgg
      · simpa [D] using hmeanAgg
    have hDdecomp : ε = ∑ I : Fin (d + 1),
        ((κ I : ℝ) / (m + 1 : ℝ)) * D I := by
      have h := avg_fixedColor_peel_nested hsum' hpos p'
        (fun x : ℝ => distToSet x ({0, 1} : Finset ℝ) ^ 2) f'
      calc
        ε = Probability.avg (fun u : Multislice (m + 1) (d + 1) κ =>
            distToSet (f' u) ({0, 1} : Finset ℝ) ^ 2) := herror'.symm
        _ = ∑ I : Fin (d + 1), ((κ I : ℝ) / (m + 1 : ℝ)) *
            Probability.avg (fun A : peelSetType (α := Fin (d + 1))
              (a := Fin.last d) (inductionReducedWeights κ I) =>
              Probability.avg (peeledRestriction (inductionReducedWeights_sum hsum' hpos I)
                A (fun v : Multislice m (d + 1) (inductionReducedWeights κ I) =>
                  distToSet (f' (fixedColorExtension p' I (hpos I) v))
                    ({0, 1} : Finset ℝ) ^ 2))) := h
        _ = ∑ I : Fin (d + 1), ((κ I : ℝ) / (m + 1 : ℝ)) * D I := by
          apply Finset.sum_congr rfl
          intro I hI
          congr 1
    have hDnonneg : ∀ I : Fin (d + 1), 0 ≤ D I := by
      intro I
      let : Nonempty (Multislice m (d + 1) (κI I)) :=
        Multislice.nonempty (hsumI I)
      let u0 : Multislice m (d + 1) (κI I) := Classical.choice (Multislice.nonempty (hsumI I))
      let A0 : Finset (Fin m) := Finset.univ.filter
        (fun j => u0.val j = Fin.last d)
      have hAcard : A0.card = κI I (Fin.last d) := by
        simpa [A0] using u0.property (Fin.last d)
      have hA0 : A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard
          (κI I (Fin.last d)) := by
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩
      let : Nonempty (peelSetType (α := Fin (d + 1))
          (a := Fin.last d) (κI I)) := ⟨⟨A0, hA0⟩⟩
      let : Nonempty (Multislice (m - κI I (Fin.last d)) d
          (lowerColorWeights (κI I))) := Multislice.nonempty (hsumLowerI I)
      dsimp [D]
      exact Probability.avg_nonneg (fun A => Probability.avg_nonneg (fun w => sq_nonneg _))
    have hterm : ∀ I : Fin (d + 1),
        ((κ I : ℝ) / (m + 1 : ℝ)) * D I ≤ ε := by
      intro I
      have hs := Finset.single_le_sum (s := (Finset.univ : Finset (Fin (d + 1))))
        (f := fun J : Fin (d + 1) =>
          ((κ J : ℝ) / (m + 1 : ℝ)) * D J)
        (fun J _ => mul_nonneg (by positivity) (hDnonneg J))
        (Finset.mem_univ I)
      have hs' : ((κ I : ℝ) / (m + 1 : ℝ)) * D I ≤
          ∑ J : Fin (d + 1), ((κ J : ℝ) / (m + 1 : ℝ)) * D J := by
        simpa using hs
      rw [← hDdecomp] at hs'
      exact hs'
    have hweight : ∀ I : Fin (d + 1), ρ ≤
        (κ I : ℝ) / (m + 1 : ℝ) := by
      intro I
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < m + 1)).2
      have hbi := hbal I
      have hmcast : (n : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hmplus.symm
      simpa [hmcast] using hbi
    have hDbound : ∀ I : Fin (d + 1), D I ≤ 2 * ε / ρ := by
      intro I
      have hmul := mul_le_mul_of_nonneg_right (hweight I) (hDnonneg I)
      have hρD : ρ * D I ≤ ε := (hmul.trans (hterm I))
      have hDI : D I ≤ ε / ρ := (le_div_iff₀ hρ).2 (by simpa [mul_comm] using hρD)
      have hdiv : 0 ≤ ε / ρ := div_nonneg hε hρ.le
      calc
        D I ≤ ε / ρ := hDI
        _ ≤ 2 * (ε / ρ) := by
          have hadd := add_le_add_left hdiv (ε / ρ)
          convert hadd using 1 <;> ring
        _ = 2 * ε / ρ := by ring
    have hpos2I : ∀ I : Fin (d + 1), ∀ x : Fin (d + 1),
        2 ≤ κI I x := by
      intro I x
      have hbi := hbalI I x
      have hmcast : (n : ℝ) = ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hmplus.symm
      have hnrho' : 2 < ρ * ((m + 1 : ℕ) : ℝ) := by
        have h := (div_lt_iff₀ hρ).mp hnrho
        rw [← hmcast]
        nlinarith
      have hstrict : (1 : ℝ) < (κI I x : ℝ) := by
        have hbi' : ρ / 2 * ((m + 1 : ℕ) : ℝ) ≤ (κI I x : ℝ) := by
          simpa using hbi
        nlinarith
      have hnat : (1 : ℕ) < κI I x := by exact_mod_cast hstrict
      omega
    have hcompLe : ∀ I : Fin (d + 1),
        κI I i0.castSucc ≤ m - κI I (Fin.last d) := by
      intro I
      have hs := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun x : Fin d => lowerColorWeights (κI I) x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      rw [hsumLowerI I] at hs
      simpa [lowerColorWeights] using hs
    have hcomp2 : ∀ I : Fin (d + 1),
        2 ≤ m - κI I (Fin.last d) := by
      intro I
      let i1 : Fin d := ⟨1, by omega⟩
      have hi0 : i0 ≠ i1 := by
        intro h
        have hv := congrArg Fin.val h
        norm_num at hv
      have hs0 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun x : Fin d => lowerColorWeights (κI I) x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      have hs1 := Finset.single_le_sum (s := (Finset.univ : Finset (Fin d)))
        (f := fun x : Fin d => lowerColorWeights (κI I) x)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i1)
      rw [hsumLowerI I] at hs0 hs1
      have h0 : 2 ≤ lowerColorWeights (κI I) i0 := by
        simpa [lowerColorWeights] using hpos2I I i0.castSucc
      have h1 : 2 ≤ lowerColorWeights (κI I) i1 := by
        simpa [lowerColorWeights] using hpos2I I i1.castSucc
      omega
    have hsumB : ∀ I : Fin (d + 1),
        ∑ i : Fin 2, peelBinaryWeights (n := m)
          (k := κI I (Fin.last d)) i = m := by
      intro I
      have hkle : κI I (Fin.last d) ≤ m := by
        have hs := Finset.single_le_sum
          (s := (Finset.univ : Finset (Fin (d + 1))))
          (f := κI I) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (Fin.last d))
        rw [hsumI I] at hs
        exact hs
      simp [peelBinaryWeights]
      exact Nat.sub_add_cancel hkle
    have hposB : ∀ I : Fin (d + 1), ∀ i : Fin 2,
        0 < peelBinaryWeights (n := m) (k := κI I (Fin.last d)) i := by
      intro I i
      fin_cases i
      · dsimp [peelBinaryWeights]
        have hc := hcomp2 I
        omega
      · dsimp [peelBinaryWeights]
        exact Nat.zero_lt_of_lt (hpos2I I (Fin.last d))
    have hbalB : ∀ I : Fin (d + 1),
        IsBalanced m 2 (peelBinaryWeights (n := m)
          (k := κI I (Fin.last d))) (ρ / 2) := by
      intro I i
      fin_cases i
      · have hbi := hbalParentI I i0.castSucc
        have hleR : (κI I i0.castSucc : ℝ) ≤
            ((m - κI I (Fin.last d) : ℕ) : ℝ) := by
          exact_mod_cast hcompLe I
        have hbi' : ρ / 2 * (m : ℝ) ≤ (κI I i0.castSucc : ℝ) := by
          simpa using hbi
        simpa [peelBinaryWeights] using hbi'.trans hleR
      · have hbi := hbalParentI I (Fin.last d)
        simpa [peelBinaryWeights] using hbi
    have happlyB : ∀ I : Fin (d + 1), ∀ (q : Multislice m 2
        (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) → ℝ) (e : ℝ),
        IsDegreeOne q →
          Probability.avg (fun u => distToSet (q u) ({0, 1} : Finset ℝ) ^ 2) = e →
          ∃ g, IsBooleanDictator g ∧
            Probability.avg (fun u => (q u - g u) ^ 2) ≤ K₂ * e := by
      intro I q e hq hqe
      have hratio0 : ρ / 2 ≤
          ((m - κI I (Fin.last d) : ℕ) : ℝ) / (m : ℝ) := by
        have hmpos : 0 < m := by omega
        apply (le_div_iff₀ (by exact_mod_cast hmpos)).2
        have hbi := hbalB I (0 : Fin 2)
        simpa [peelBinaryWeights] using hbi
      have hratio1 : ρ / 2 ≤ (κI I (Fin.last d) : ℝ) / (m : ℝ) := by
        have hmpos : 0 < m := by omega
        apply (le_div_iff₀ (by exact_mod_cast hmpos)).2
        have hbi := hbalB I (1 : Fin 2)
        simpa [peelBinaryWeights] using hbi
      exact hbin m (κI I (Fin.last d))
        (peelBinaryWeights (n := m) (k := κI I (Fin.last d)))
        (by simp [peelBinaryWeights]) (by simp [peelBinaryWeights])
        (hpos2I I (Fin.last d)) (hcomp2 I) hratio1 hratio0 q e hq hqe

    let CfunI : (I : Fin (d + 1)) →
        peelSetType (α := Fin (d + 1)) (a := Fin.last d) (κI I) → ℝ :=
      fun I => Classical.choose (haggI I)
    have hCfunI : ∀ I : Fin (d + 1), ∀ A : peelSetType (α := Fin (d + 1))
        (a := Fin.last d) (κI I), CfunI I A = 0 ∨ CfunI I A = 1 := by
      intro I A
      exact (Classical.choose_spec (haggI I)).1 A
    have hpieceAggI : ∀ I : Fin (d + 1),
        Probability.avg (fun A : peelSetType (α := Fin (d + 1))
          (a := Fin.last d) (κI I) =>
          Probability.avg (fun w =>
            (peeledRestriction (hsumI I) A (FI I) w - CfunI I A) ^ 2)) ≤
          L * D I := by
      intro I
      exact (Classical.choose_spec (haggI I)).2.1
    have hmeanAggI : ∀ I : Fin (d + 1),
        Probability.avg (fun A : peelSetType (α := Fin (d + 1))
          (a := Fin.last d) (κI I) =>
          (Probability.avg (peeledRestriction (hsumI I) A (FI I)) - CfunI I A) ^ 2) ≤
          L * D I := by
      intro I
      exact (Classical.choose_spec (haggI I)).2.2
    have hμdistI : ∀ I : Fin (d + 1),
        Probability.avg (fun u : Multislice m 2
          (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
          distToSet
            (peeledMean (hsumI I)
              ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I))
            ({0, 1} : Finset ℝ) ^ 2) ≤ L * D I := by
      intro I
      let : Nonempty (Multislice m (d + 1) (κI I)) :=
        Multislice.nonempty (hsumI I)
      let u0 : Multislice m (d + 1) (κI I) :=
        Classical.choice (Multislice.nonempty (hsumI I))
      let A0 : Finset (Fin m) := Finset.univ.filter
        (fun j => u0.val j = Fin.last d)
      have hAcard : A0.card = κI I (Fin.last d) := by
        simpa [A0] using u0.property (Fin.last d)
      have hA0 : A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard
          (κI I (Fin.last d)) := by
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hAcard⟩
      let : Nonempty (peelSetType (α := Fin (d + 1))
          (a := Fin.last d) (κI I)) := ⟨⟨A0, hA0⟩⟩
      let : Nonempty (Multislice (m - κI I (Fin.last d)) d
          (lowerColorWeights (κI I))) :=
        Multislice.nonempty (hsumLowerI I)
      have hpoint : ∀ A : peelSetType (α := Fin (d + 1))
          (a := Fin.last d) (κI I),
          distToSet (peeledMean (hsumI I) A (FI I))
              ({0, 1} : Finset ℝ) ^ 2 ≤
            (Probability.avg (peeledRestriction (hsumI I) A (FI I)) - CfunI I A) ^ 2 := by
        intro A
        have hmem : CfunI I A ∈ ({0, 1} : Finset ℝ) := by
          rcases hCfunI I A with h0 | h1
          · simp [h0]
          · simp [h1]
        have hdist := distToSet_sq_le_sq_of_mem
          (Probability.avg (peeledRestriction (hsumI I) A (FI I)))
          (CfunI I A) ({0, 1} : Finset ℝ) hmem
        simpa [peeledMean] using hdist
      have havgPoint := Probability.avg_le_avg hpoint
      have htransport :
          Probability.avg (fun u : Multislice m 2
            (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
            distToSet
              (peeledMean (hsumI I)
                ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I))
              ({0, 1} : Finset ℝ) ^ 2) =
          Probability.avg (fun A : peelSetType (α := Fin (d + 1))
            (a := Fin.last d) (κI I) =>
            distToSet (peeledMean (hsumI I) A (FI I))
              ({0, 1} : Finset ℝ) ^ 2) := by
        exact Probability.avg_equiv (peelSetBinaryEquivOfWeights (hsumI I)).symm
          (fun A => distToSet (peeledMean (hsumI I) A (FI I))
            ({0, 1} : Finset ℝ) ^ 2)
      rw [htransport]
      exact havgPoint.trans (hmeanAggI I)
    have hinfMeanI : ∀ I : Fin (d + 1), ∀ x y : Fin m,
        pairInfluence x y
          (fun u : Multislice m 2
            (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
            peeledMean (hsumI I)
              ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I)) ≤
          4 * δpair := by
      intro I
      have hmIpos : 0 < m - κI I (Fin.last d) :=
        lt_of_lt_of_le (by norm_num) (hcomp2 I)
      apply peeledMean_pairInfluence_le (hsumI I) hmIpos (FI I)
        (aI0 I) (aI I) (hreprI I) base (patternI I) δpair hδpair v
        (hrowsI I)
      intro j
      funext i
      have hv := hpatternRest' (p'.succAbove j)
        (Fin.succAbove_ne p' j)
      simpa [patternI] using congrFun hv i
    have hsmallI : ∀ I : Fin (d + 1),
        2 * (4 * δpair) + 8 * K₂ *
            Probability.avg (fun u : Multislice m 2
              (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
              distToSet
                (peeledMean (hsumI I)
                  ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I))
                ({0, 1} : Finset ℝ) ^ 2) < (ρ / 2) ^ 2 := by
      intro I
      have hμbound :
          Probability.avg (fun u : Multislice m 2
            (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
            distToSet
              (peeledMean (hsumI I)
                ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I))
              ({0, 1} : Finset ℝ) ^ 2) ≤ L * (2 * ε / ρ) := by
        exact (hμdistI I).trans
          (mul_le_mul_of_nonneg_left (hDbound I) hL.le)
      have hμmul :
          8 * K₂ *
              Probability.avg (fun u : Multislice m 2
                (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
                distToSet
                  (peeledMean (hsumI I)
                    ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I))
                ({0, 1} : Finset ℝ) ^ 2) ≤
            16 * K₂ * L * ε / ρ := by
        have hmul := mul_le_mul_of_nonneg_left hμbound (by positivity : (0 : ℝ) ≤ 8 * K₂)
        calc
          _ ≤ 8 * K₂ * (L * (2 * ε / ρ)) := hmul
          _ = 16 * K₂ * L * ε / ρ := by ring
      have hepsb : ε < ρ ^ 4 / 256 := lt_of_lt_of_le hεsmall hε₀b
      have hfirst : 32 * ε / ρ ^ 2 < ρ ^ 2 / 8 := by
        apply (div_lt_iff₀ hρsq).2
        nlinarith [hepsb]
      have hepse : ε < ρ ^ 3 / (128 * (K₂ + 1) * (L + 1)) :=
        lt_of_lt_of_le hεsmall hε₀e
      have hden : 0 < 128 * (K₂ + 1) * (L + 1) := by positivity
      have hcross : ε * (128 * (K₂ + 1) * (L + 1)) < ρ ^ 3 :=
        (lt_div_iff₀ hden).mp hepse
      have hfactor : 16 * K₂ * L * ε ≤
          16 * (K₂ + 1) * (L + 1) * ε := by
        have hεnonneg : 0 ≤ ε := hε
        nlinarith [hK₂, hL]
      have hsecond : 16 * K₂ * L * ε / ρ < ρ ^ 2 / 8 := by
        apply (div_lt_iff₀ hρ).2
        have hbound : 16 * (K₂ + 1) * (L + 1) * ε < ρ ^ 3 / 8 := by
          apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 8)).2
          nlinarith [hcross]
        have hbound' := hfactor.trans_lt hbound
        convert hbound' using 1; ring
      dsimp [δpair]
      have hμadd := add_le_add_left hμmul (8 * δpair)
      calc
        2 * (4 * δpair) + 8 * K₂ *
              Probability.avg (fun u : Multislice m 2
                (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
                distToSet
                  (peeledMean (hsumI I)
                    ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I))
                ({0, 1} : Finset ℝ) ^ 2) ≤
            8 * δpair + 16 * K₂ * L * ε / ρ := by
          have htwice : 2 * (4 * δpair) = 8 * δpair := by ring
          rw [htwice]
          convert hμadd using 1 <;> ring
        _ = 32 * ε / ρ ^ 2 + 16 * K₂ * L * ε / ρ := by
          dsimp [δpair]
          ring
        _ < ρ ^ 2 / 8 + ρ ^ 2 / 8 := add_lt_add hfirst hsecond
        _ = (ρ / 2) ^ 2 := by ring
    have hCresult : ∀ I : Fin (d + 1), ∃ C : ℝ,
        (C = 0 ∨ C = 1) ∧
        Probability.avg (fun u : Multislice m 2
          (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
          (peeledMean (hsumI I)
            ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I) - C) ^ 2) ≤
          K₂ * (L * D I) ∧
        (Probability.avg (fun u : Multislice m 2
          (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
          peeledMean (hsumI I)
            ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I)) - C) ^ 2 ≤
          K₂ * (L * D I) := by
      intro I
      exact peeledMean_constant_piece (hsumI I)
        (lt_of_lt_of_le (by norm_num) (hcomp2 I))
        (by positivity : 0 < ρ / 2) hK₂.le
        (hsumB I) (hposB I) (hbalB I) (happlyB I) (FI I) (aI0 I) (aI I)
        (hreprI I) (CfunI I) (hCfunI I) (hmeanAggI I)
        (hinfMeanI I) (hsmallI I)
    let C : Fin (d + 1) → ℝ := fun I => Classical.choose (hCresult I)
    have hCspec : ∀ I : Fin (d + 1),
        (C I = 0 ∨ C I = 1) ∧
        Probability.avg (fun u : Multislice m 2
          (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
          (peeledMean (hsumI I)
            ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I) - C I) ^ 2) ≤
          K₂ * (L * D I) ∧
        (Probability.avg (fun u : Multislice m 2
          (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
          peeledMean (hsumI I)
            ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I)) - C I) ^ 2 ≤
          K₂ * (L * D I) := by
      intro I
      exact (Classical.choose_spec (hCresult I))
    have hCbool : ∀ I : Fin (d + 1), C I = 0 ∨ C I = 1 := by
      intro I
      exact (hCspec I).1
    have hfixedI : ∀ I : Fin (d + 1),
        Probability.avg (fun v : Multislice m (d + 1) (κI I) =>
          (f' (fixedColorExtension p' I (hpos I) v) - C I) ^ 2) ≤ M * D I := by
      intro I
      have hglobalA :
          Probability.avg (fun A : peelSetType (α := Fin (d + 1))
            (a := Fin.last d) (κI I) =>
            (Probability.avg (peeledRestriction (hsumI I) A (FI I)) - C I) ^ 2) ≤
          K₂ * (L * D I) := by
        have htransport :
            Probability.avg (fun u : Multislice m 2
              (peelBinaryWeights (n := m) (k := κI I (Fin.last d))) =>
              (peeledMean (hsumI I)
                ((peelSetBinaryEquivOfWeights (hsumI I)).symm u) (FI I) - C I) ^ 2) =
            Probability.avg (fun A : peelSetType (α := Fin (d + 1))
              (a := Fin.last d) (κI I) =>
              (Probability.avg (peeledRestriction (hsumI I) A (FI I)) - C I) ^ 2) := by
          exact Probability.avg_equiv (peelSetBinaryEquivOfWeights (hsumI I)).symm
            (fun A => (Probability.avg (peeledRestriction (hsumI I) A (FI I)) - C I) ^ 2)
        rw [← htransport]
        exact (hCspec I).2.1
      have hfixed := peeled_constant_reassembly_bound (hsumI I) (FI I) L K₂ (D I)
        (CfunI I) (C I) (hpieceAggI I) (hmeanAggI I) hglobalA
      have havgEq :
          Probability.avg (fun v : Multislice m (d + 1) (κI I) =>
            (FI I v - C I) ^ 2) =
          Probability.avg (fun A : peelSetType (α := Fin (d + 1))
            (a := Fin.last d) (κI I) =>
            Probability.avg (fun w =>
              (peeledRestriction (hsumI I) A (FI I) w - C I) ^ 2)) := by
        have h := avg_peel_restriction (hsumI I)
          (fun v : Multislice m (d + 1) (κI I) => (FI I v - C I) ^ 2)
        calc
          _ = Probability.avg (fun A : peelSetType (α := Fin (d + 1))
              (a := Fin.last d) (κI I) =>
              Probability.avg (fun w =>
                peeledRestriction (hsumI I) A
                  (fun v : Multislice m (d + 1) (κI I) =>
                    (FI I v - C I) ^ 2) w)) := h
          _ = _ := by
            apply congrArg Probability.avg
            funext A
            apply congrArg Probability.avg
            funext w
            rfl
      have hfixedFI :
          Probability.avg (fun v : Multislice m (d + 1) (κI I) =>
            (FI I v - C I) ^ 2) ≤ M * D I := by
        rw [havgEq]
        simpa [M] using hfixed
      simpa [FI] using hfixedFI
    have hweighted :
        ∑ I : Fin (d + 1), ((κ I : ℝ) / (m + 1 : ℝ)) *
          Probability.avg (fun v : Multislice m (d + 1) (κI I) =>
            (f' (fixedColorExtension p' I (hpos I) v) - C I) ^ 2) ≤ M * ε := by
      calc
        _ ≤ ∑ I : Fin (d + 1), ((κ I : ℝ) / (m + 1 : ℝ)) * (M * D I) := by
          apply Finset.sum_le_sum
          intro I hI
          exact mul_le_mul_of_nonneg_left (hfixedI I) (by positivity)
        _ = M * ε := by
          calc
            _ = M * (∑ I : Fin (d + 1),
                ((κ I : ℝ) / (m + 1 : ℝ)) * D I) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro I hI
              ring
            _ = M * ε := by rw [← hDdecomp]
    obtain ⟨g', hg'dict, hbound'⟩ := fixedColor_constant_reassembly
      hsum' hpos p' f' C hCbool (M * ε) hweighted
    let g : Multislice n (d + 1) κ → ℝ := fun u => g' (eCast.symm u)
    have hgdict : IsDictator g := by
      rcases hg'dict.1 with hconst | ⟨j, h, hj⟩
      · left
        rcases hconst with ⟨v, hv⟩
        refine ⟨v, ?_⟩
        funext u
        simp [g, hv]
      · right
        refine ⟨castFin j, h, ?_⟩
        funext u
        simp [g, hj, eCast, multisliceCastEquiv, castFin]
    have hgbool : IsBooleanFun g := by
      intro u
      rcases hg'dict.2 (eCast.symm u) with h0 | h1
      · left
        simpa [g] using h0
      · right
        simpa [g] using h1
    have htransportErr :
        Probability.avg (fun u : Multislice n (d + 1) κ =>
          (f u - g u) ^ 2) =
        Probability.avg (fun v : Multislice (m + 1) (d + 1) κ =>
          (f' v - g' v) ^ 2) := by
      simpa [g, f', eCast] using
        (avg_multisliceCastEquiv hmplus
          (fun v : Multislice (m + 1) (d + 1) κ =>
            (f' v - g' v) ^ 2))
    refine ⟨g, ⟨hgdict, hgbool⟩, ?_⟩
    rw [htransportErr]
    exact hbound'.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)


/-! ## Theorem 3.1, the statement proved by induction on the number of colours -/

/-- **Theorem 3.1.** Fix `c ≥ 2` colours and a balance parameter `ρ > 0`. There is
`N = N(c,ρ)` and `K = K(c,ρ)` such that for every `ρ`-balanced multislice on `n ≥ N` points and
`c` colours: if `f : U_κ → ℝ` has degree one and `E[dist(f,{0,1})²] = ε`, there is a Boolean
dictator `g` with `E[(f-g)²] ≤ K·ε`. -/
theorem fkn_multislice_induction (c : ℕ) (hc : 2 ≤ c) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧
      ∀ (n : ℕ) (κ : Fin c → ℕ), N ≤ n →
        (∑ i : Fin c, κ i = n) → IsBalanced n c κ ρ →
        ∀ (f : Multislice n c κ → ℝ) (ε : ℝ), IsDegreeOne f →
          Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε →
          ∃ g : Multislice n c κ → ℝ, IsBooleanDictator g ∧
            Probability.avg (fun u => (f u - g u) ^ 2) ≤ K * ε := by
  revert ρ
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro ρ hρ
    by_cases hc2 : c = 2
    · subst c
      exact fkn_multislice_induction_base ρ hρ
    · have hc3 : 3 ≤ c := by omega
      let d : ℕ := c - 1
      have hd : 2 ≤ d := by
        dsimp [d]
        omega
      obtain ⟨N₀, K₀, hK₀, hprev⟩ :=
        ih d (by dsimp [d]; omega) hd (ρ / 2) (by positivity)
      have hstep := fkn_multislice_induction_step d hd ρ hρ N₀ K₀ hK₀ hprev
      have hdc : d + 1 = c := by
        dsimp [d]
        omega
      rw [← hdc]
      exact hstep

/-! ## Theorem 1.1, the FKN theorem for the multislice -/

/-- A Boolean dictator is contained in the degree-one space.  This is the affine-space
consequence needed when the induction output is replaced by its residual `h = f - g`. -/
theorem isDegreeOne_of_isBooleanDictator {g : Multislice n c κ → ℝ}
    (hg : IsBooleanDictator g) : IsDegreeOne g := by
  rcases hg.1 with ⟨v, hv⟩ | ⟨j, h, hj⟩
  · rw [hv]
    exact isPolyDegreeOne_const v
  · rw [hj]
    exact isPolyDegreeOne_dictator j h

/-- Translating a Boolean value preserves the comparison with the three-point rounding set. -/
theorem distToSet_sub_boolean_pm_one_sq_le (x y : ℝ) (hy : y = 0 ∨ y = 1) :
    distToSet (x - y) ({0, -1, 1} : Finset ℝ) ^ 2 ≤
      distToSet x ({0, 1} : Finset ℝ) ^ 2 := by
  rw [distToSet_zero_pm_one_sq, distToSet_zero_one_sq]
  rcases hy with rfl | rfl <;> split_ifs <;>
    nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]

/-- The fourth power pays for the tails lost when replacing three-point rounding by a square. -/
theorem sq_le_distToSet_zero_pm_one_sq_add_fourth (x : ℝ) :
    x ^ 2 ≤ distToSet x ({0, -1, 1} : Finset ℝ) ^ 2 + 4 * x ^ 4 := by
  rw [distToSet_zero_pm_one_sq]
  split_ifs with hneg hpos
  · have hu : 0 ≤ -2 * x - 1 := by linarith
    have hpoly : 0 ≤ (-2 * x - 1) ^ 4 + 4 * (-2 * x - 1) ^ 3 +
        6 * (-2 * x - 1) ^ 2 + 1 := by positivity
    nlinarith
  · nlinarith [sq_nonneg x]
  · have hu : 0 ≤ 2 * x - 1 := by linarith
    have hpoly : 0 ≤ (2 * x - 1) ^ 4 + 4 * (2 * x - 1) ^ 3 +
        6 * (2 * x - 1) ^ 2 + 1 := by positivity
    nlinarith

/-- **Theorem 1.1.** Fix `c ≥ 2` colours and `ρ > 0`. There are `N = N(c,ρ)` and `K` such that
for all integer weights `κ` summing to `n ≥ N`, `ρ`-balanced: (1) if `f : U_κ → ℝ` has degree ≤ 1
and `E[dist(f,\{0,1\})²] = ε`, there is a Boolean dictator `g` with `E[(f-g)²] ≤ ε + K·ε²`;
(2) if `F : U_κ → \{0,1\}` satisfies `‖F^{>1}‖² = ε`, there is a Boolean dictator `g` with
`E[(F-g)²] ≤ 4ε + K·ε²`. Since `F` and `g` are Boolean, `E[(F-g)²] = Pr[F ≠ g]`. -/
theorem fkn_multislice (c : ℕ) (hc : 2 ≤ c) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (N : ℕ) (K : ℝ), 0 < K ∧
      ∀ (n : ℕ) (κ : Fin c → ℕ), N ≤ n →
        (∑ i : Fin c, κ i = n) → IsBalanced n c κ ρ →
        ((∀ (f : Multislice n c κ → ℝ) (ε : ℝ), IsDegreeOne f →
            Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε →
            ∃ g : Multislice n c κ → ℝ, IsBooleanDictator g ∧
              Probability.avg (fun u => (f u - g u) ^ 2) ≤ ε + K * ε ^ 2) ∧
         (∀ (F : Multislice n c κ → ℝ) (ε : ℝ), IsBooleanFun F →
            degreeOneResidualSq n c κ F = ε →
            ∃ g : Multislice n c κ → ℝ, IsBooleanDictator g ∧
              Probability.avg (fun u => (F u - g u) ^ 2) ≤ 4 * ε + K * ε ^ 2)) := by
  obtain ⟨N₀, K₀, hK₀, hind⟩ := fkn_multislice_induction c hc ρ hρ
  obtain ⟨N₄, K₄, hK₄, hfour⟩ := fow18_degreeOne_fourth_moment c ρ hρ
  let K₁ : ℝ := 4 * K₄ * K₀ ^ 2
  have hK₁ : 0 < K₁ := by
    dsimp [K₁]
    positivity
  refine ⟨max N₀ N₄, 4 * K₁, by positivity, ?_⟩
  intro n κ hn hsum hbal
  let : Nonempty (Multislice n c κ) := Multislice.nonempty hsum
  have hn₀ : N₀ ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hn₄ : N₄ ≤ n := le_trans (Nat.le_max_right _ _) hn
  have hind' := hind n κ hn₀ hsum hbal
  have hfour' := hfour n κ hn₄ hsum hbal
  have hfirst_tight :
      ∀ (f : Multislice n c κ → ℝ) (ε : ℝ), IsDegreeOne f →
        Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε →
        ∃ g : Multislice n c κ → ℝ, IsBooleanDictator g ∧
          Probability.avg (fun u => (f u - g u) ^ 2) ≤ ε + K₁ * ε ^ 2 := by
    intro f ε hf hε
    obtain ⟨g, hg, hfg⟩ := hind' f ε hf hε
    let h : Multislice n c κ → ℝ := fun u => f u - g u
    have hgd : IsDegreeOne g := isDegreeOne_of_isBooleanDictator hg
    have hhd : IsDegreeOne h := by
      have hneg := hgd.smul (-1)
      have hadd := hf.add hneg
      change IsPolyDegreeOne (fun u => f u - g u)
      simpa only [sub_eq_add_neg, neg_one_mul] using hadd
    have hεnonneg : 0 ≤ ε := by
      rw [← hε]
      exact Probability.avg_nonneg (fun u => sq_nonneg (distToSet (f u) ({0, 1} : Finset ℝ)))
    have hdist :
        Probability.avg (fun u => distToSet (h u) ({0, -1, 1} : Finset ℝ) ^ 2) ≤ ε := by
      calc
        Probability.avg (fun u => distToSet (h u) ({0, -1, 1} : Finset ℝ) ^ 2) ≤
            Probability.avg (fun u => distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) := by
          apply Probability.avg_le_avg
          intro u
          exact distToSet_sub_boolean_pm_one_sq_le (f u) (g u) (hg.2 u)
        _ = ε := hε
    have hsq :
        Probability.avg (fun u => (h u) ^ 2) ≤
          Probability.avg (fun u => distToSet (h u) ({0, -1, 1} : Finset ℝ) ^ 2) +
            4 * Probability.avg (fun u => (h u) ^ 4) := by
      calc
        Probability.avg (fun u => (h u) ^ 2) ≤
            Probability.avg (fun u => distToSet (h u) ({0, -1, 1} : Finset ℝ) ^ 2 +
              4 * (h u) ^ 4) := by
          apply Probability.avg_le_avg
          intro u
          exact sq_le_distToSet_zero_pm_one_sq_add_fourth (h u)
        _ = Probability.avg (fun u => distToSet (h u) ({0, -1, 1} : Finset ℝ) ^ 2) +
              4 * Probability.avg (fun u => (h u) ^ 4) := by
          rw [Probability.avg_add, Probability.avg_mul_left]
    have h2nonneg : 0 ≤ Probability.avg (fun u => (h u) ^ 2) :=
      Probability.avg_nonneg (fun u => sq_nonneg (h u))
    have h2upper : Probability.avg (fun u => (h u) ^ 2) ≤ K₀ * ε := by
      simpa [h] using hfg
    have hK₀ε : 0 ≤ K₀ * ε := mul_nonneg (le_of_lt hK₀) hεnonneg
    have h2sq : (Probability.avg (fun u => (h u) ^ 2)) ^ 2 ≤ (K₀ * ε) ^ 2 := by
      nlinarith
    have hbound : Probability.avg (fun u => (h u) ^ 2) ≤ ε + K₁ * ε ^ 2 := by
      calc
        Probability.avg (fun u => (h u) ^ 2) ≤
            Probability.avg (fun u => distToSet (h u) ({0, -1, 1} : Finset ℝ) ^ 2) +
              4 * Probability.avg (fun u => (h u) ^ 4) := hsq
        _ ≤ ε + 4 * Probability.avg (fun u => (h u) ^ 4) := by nlinarith [hdist]
        _ ≤ ε + 4 * (K₄ * (Probability.avg (fun u => (h u) ^ 2)) ^ 2) := by
          nlinarith [hfour' h hhd]
        _ ≤ ε + 4 * (K₄ * (K₀ * ε) ^ 2) := by
          have hK₄ : 0 ≤ K₄ := le_of_lt hK₄
          nlinarith [h2sq]
        _ = ε + K₁ * ε ^ 2 := by
          dsimp [K₁]
          ring
    refine ⟨g, hg, ?_⟩
    simpa [h] using hbound
  constructor
  · intro f ε hf hε
    obtain ⟨g, hg, hbound⟩ := hfirst_tight f ε hf hε
    refine ⟨g, hg, ?_⟩
    have hεsq : 0 ≤ ε ^ 2 := sq_nonneg ε
    nlinarith [hbound, hK₁]
  · intro F ε hF hres
    let f : Multislice n c κ → ℝ := degreeOneProjection n c κ F
    have hf : IsDegreeOne f := by
      simpa [f] using isDegreeOne_degreeOneProjection n c κ F
    have hproj : Probability.avg (fun u => (F u - f u) ^ 2) = ε := by
      simpa [f, degreeOneResidualSq] using hres
    let ε₁ : ℝ := Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2)
    have hε₁eq :
        Probability.avg (fun u => (distToSet (f u) ({0, 1} : Finset ℝ)) ^ 2) = ε₁ := by
      rfl
    have hε₁le : ε₁ ≤ ε := by
      dsimp [ε₁]
      calc
        Probability.avg (fun u => distToSet (f u) ({0, 1} : Finset ℝ) ^ 2) ≤
            Probability.avg (fun u => (F u - f u) ^ 2) := by
          apply Probability.avg_le_avg
          intro u
          have hmem : F u ∈ ({0, 1} : Finset ℝ) := by
            rcases hF u with h0 | h1
            · simp [h0]
            · simp [h1]
          have hpoint := distToSet_sq_le_sq_of_mem (f u) (F u)
            ({0, 1} : Finset ℝ) hmem
          convert hpoint using 1; ring
        _ = ε := hproj
    obtain ⟨g, hg, hfg⟩ := hfirst_tight f ε₁ hf hε₁eq
    refine ⟨g, hg, ?_⟩
    have htri :
        Probability.avg (fun u => (F u - g u) ^ 2) ≤
          2 * Probability.avg (fun u => (F u - f u) ^ 2) +
            2 * Probability.avg (fun u => (f u - g u) ^ 2) := by
      calc
        Probability.avg (fun u => (F u - g u) ^ 2) ≤
            Probability.avg (fun u => 2 * (F u - f u) ^ 2 + 2 * (f u - g u) ^ 2) := by
          apply Probability.avg_le_avg
          intro u
          nlinarith [sq_nonneg ((F u - f u) - (f u - g u))]
        _ = 2 * Probability.avg (fun u => (F u - f u) ^ 2) +
            2 * Probability.avg (fun u => (f u - g u) ^ 2) := by
          rw [Probability.avg_add, Probability.avg_mul_left, Probability.avg_mul_left]
    have hεnonneg : 0 ≤ ε := by
      rw [← hres, degreeOneResidualSq]
      exact Probability.avg_nonneg (fun u => sq_nonneg (F u - degreeOneProjection n c κ F u))
    have hε₁nonneg : 0 ≤ ε₁ := by
      dsimp [ε₁]
      exact Probability.avg_nonneg (fun u => sq_nonneg (distToSet (f u) ({0, 1} : Finset ℝ)))
    have hε₁sq : ε₁ ^ 2 ≤ ε ^ 2 := by
      nlinarith
    calc
      Probability.avg (fun u => (F u - g u) ^ 2) ≤
          2 * ε + 2 * (ε₁ + K₁ * ε₁ ^ 2) := by
        have htri' := htri
        rw [hproj] at htri'
        nlinarith [htri', hfg]
      _ ≤ 4 * ε + (4 * K₁) * ε ^ 2 := by
        nlinarith [hε₁le, hε₁sq, hεnonneg, hε₁nonneg]

end Slice.FKN
