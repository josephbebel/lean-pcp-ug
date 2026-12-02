import Hardness.HastadKhot.Iterated.Test

/-!
# Tools for the fixing step of Håstad–Khot §3.2

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*,
Theory of Computing 1 (2005), §3.2.1, the sentence "let us fix the values of `f_i`, `i ≠ k`,
`f'_j`, `j ≠ k` and `(W_l, g_l, g'_l)` for `l ≠ k` in such a way that the conditional expectation of
`Π_S` remains at least `T_S`".

`Hardness.HastadKhot.Iterated.Test` proves that step for a uniform average over an abstract product
(`exists_fix_abs_uavg_le`, `uavg_prod`, `uavg_equiv`).  This file proves the versions the iterated
tests need:

* the `4k` query functions live in function spaces `Fin k → BoolCube _`, of which exactly one
  coordinate stays random — `uavg_fun_split` writes the average as a product average, using
  `Equiv.funSplitAt`;
* the `k` sets `W_l` are not uniform: they are drawn from `iterQ`, a product of copies of the
  conditional distribution `condW` of `W` given `U`.  `sum_iterQ_split` is the corresponding
  splitting, and `exists_fix_weighted` is "fix so as not to decrease" for a probability weight
  rather than a uniform one.

Nothing here is specific to the almost disjoint sets test of §3.2.1; the bipartite graph test of
§3.2.2 uses the same facts.
-/

namespace Hardness.HastadKhot

open PCP Games

open scoped BigOperators

noncomputable section

/-! ## Uniform averages: `Boolean.Cube.avg`, commutation, and splitting off one coordinate -/

/-- `uavg` on a Boolean cube is `Boolean.Cube.avg`.  (`uavg` is the uniform average over an
arbitrary finite type, used because the `4k`-tuple of query functions is not a single cube.) -/
theorem uavg_eq_cube_avg {ι : Type*} [Fintype ι] [DecidableEq ι] (F : BoolCube ι → ℝ) :
    uavg F = Boolean.Cube.avg (ι := ι) F := by
  unfold uavg Boolean.Cube.avg
  rw [div_eq_inv_mul, one_div]

/-- Two independent uniform averages commute. -/
theorem uavg_comm {γ δ : Type*} [Fintype γ] [Fintype δ] (F : γ → δ → ℝ) :
    uavg (fun a : γ => uavg (fun b : δ => F a b))
      = uavg (fun b : δ => uavg (fun a : γ => F a b)) := by
  rw [← uavg_prod F, ← uavg_prod (fun b : δ => fun a : γ => F a b)]
  exact (uavg_equiv (Equiv.prodComm δ γ) (fun z : γ × δ => F z.1 z.2)).symm

/-- **Splitting off one coordinate of a function space.**  Averaging uniformly over `v : ι → Z` is
averaging over the value at `i₀` and, independently, over the restriction to `ι ∖ {i₀}` — with the
restriction on the *outside*, which is the order the fixing step needs.

This is `uavg_prod` transported along `Equiv.funSplitAt`; it is what turns "fix `f_i` for `i ≠ k`"
into an instance of the abstract `exists_fix_abs_uavg_le`. -/
theorem uavg_fun_split {ι Z : Type*} [DecidableEq ι] [Fintype ι] [Fintype Z] (i₀ : ι)
    (Φ : (ι → Z) → ℝ) :
    uavg Φ = uavg (fun r : {j : ι // j ≠ i₀} → Z =>
      uavg (fun z : Z => Φ ((Equiv.funSplitAt i₀ Z).symm (z, r)))) := by
  have h1 : uavg (fun p : Z × ({j : ι // j ≠ i₀} → Z) =>
      Φ ((Equiv.funSplitAt i₀ Z).symm p)) = uavg Φ :=
    uavg_equiv (Equiv.funSplitAt i₀ Z).symm Φ
  rw [← h1]
  rw [uavg_prod (fun (z : Z) (r : {j : ι // j ≠ i₀} → Z) =>
    Φ ((Equiv.funSplitAt i₀ Z).symm (z, r)))]
  exact uavg_comm _

/-- The value of a split function at the distinguished coordinate. -/
@[simp] theorem funSplitAt_symm_self {ι Z : Type*} [DecidableEq ι] (i₀ : ι) (z : Z)
    (r : {j : ι // j ≠ i₀} → Z) :
    (Equiv.funSplitAt i₀ Z).symm (z, r) i₀ = z := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

/-- The value of a split function away from the distinguished coordinate. -/
@[simp] theorem funSplitAt_symm_of_ne {ι Z : Type*} [DecidableEq ι] {i₀ : ι} (z : Z)
    (r : {j : ι // j ≠ i₀} → Z) {j : ι} (hj : j ≠ i₀) :
    (Equiv.funSplitAt i₀ Z).symm (z, r) j = r ⟨j, hj⟩ := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt, hj]

/-! ## "Fix so as not to decrease", for a probability weight -/

/-- **`exists_fix_abs_uavg_le` for a non-uniform probability weight.**  Some point carries a value
at least as large in absolute value as the weighted average.

The `W_l` of §3.2 are drawn from the conditional distribution of `W` given `U`, not uniformly, so
the uniform statement `exists_fix_abs_uavg_le` does not apply to them. -/
theorem exists_fix_weighted {γ : Type*} [Fintype γ] [Nonempty γ] (w : γ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1) (F : γ → ℝ) :
    ∃ a : γ, |∑ i, w i * F i| ≤ |F a| := by
  classical
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (Finset.univ : Finset γ)
    (fun a => |F a|) Finset.univ_nonempty
  refine ⟨a, ?_⟩
  calc |∑ i, w i * F i| ≤ ∑ i, |w i * F i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, w i * |F i| :=
        Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]
    _ ≤ ∑ i, w i * |F a| :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ha i (Finset.mem_univ i)) (hw i)
    _ = |F a| := by rw [← Finset.sum_mul, hsum, one_mul]

/-- `sum_pi_prod'` for an arbitrary finite index type: summing a product of coordinatewise factors
over all tuples factorises. -/
theorem sum_pi_prod_gen {ι Z : Type*} [Fintype ι] [DecidableEq ι] [Fintype Z]
    (F : ι → Z → ℝ) :
    (∑ v : ι → Z, ∏ j : ι, F j (v j)) = ∏ j : ι, (∑ z : Z, F j z) := by
  classical
  have h := Finset.prod_univ_sum (fun _ : ι => (Finset.univ : Finset Z)) F
  simp only [Fintype.piFinset_univ] at h
  rw [← h]

/-! ## Splitting the iterated question distribution at one coordinate -/

section Dist

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

/-- The conditional distribution of `W` given `U = x`, as a weight on `Y`.  With the `0/0 = 0`
convention it is the zero weight when `qMargin G x = 0`, so `sum_condW` and `sum_restW` assume
`qMargin G x ≠ 0`. -/
def condW (G : ProjectionGame X Y A B) (x : X) (y : Y) : ℝ :=
  (G.q.p (x, y) : ℝ) / qMargin G x

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem condW_nonneg (G : ProjectionGame X Y A B) (x : X) (y : Y) : 0 ≤ condW G x y :=
  div_nonneg (G.q.p (x, y)).coe_nonneg (qMargin_nonneg G x)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem sum_condW (G : ProjectionGame X Y A B) {x : X} (hx : qMargin G x ≠ 0) :
    (∑ y : Y, condW G x y) = 1 := by
  unfold condW
  rw [← Finset.sum_div]
  exact div_self hx

/-- The weight `iterQ` puts on the *other* `k − 1` sets, once `W_{l₀}` has been split off. -/
def restW (G : ProjectionGame X Y A B) {k : ℕ} (l₀ : Fin k) (x : X)
    (r : {l : Fin k // l ≠ l₀} → Y) : ℝ :=
  ∏ j : {l : Fin k // l ≠ l₀}, condW G x (r j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem restW_nonneg (G : ProjectionGame X Y A B) {k : ℕ} (l₀ : Fin k) (x : X)
    (r : {l : Fin k // l ≠ l₀} → Y) : 0 ≤ restW G l₀ x r :=
  Finset.prod_nonneg fun j _ => condW_nonneg G x (r j)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem sum_restW (G : ProjectionGame X Y A B) {k : ℕ} (l₀ : Fin k) {x : X}
    (hx : qMargin G x ≠ 0) : (∑ r : {l : Fin k // l ≠ l₀} → Y, restW G l₀ x r) = 1 := by
  classical
  unfold restW
  rw [sum_pi_prod_gen (fun _ : {l : Fin k // l ≠ l₀} => fun y : Y => condW G x y)]
  rw [Finset.prod_congr rfl fun j _ => sum_condW G hx, Finset.prod_const_one]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- **The `l₀`-th coordinate of `iterQ` split off.**  The `k` sets are conditionally i.i.d. given
`U`, so the weight factorises as `q_X(U) · c(W_{l₀}) · ∏_{l ≠ l₀} c(W_l)`. -/
theorem iterQ_funSplit (G : ProjectionGame X Y A B) {k : ℕ} (l₀ : Fin k) (x : X)
    (y : Y) (r : {l : Fin k // l ≠ l₀} → Y) :
    iterQ G x ((Equiv.funSplitAt l₀ Y).symm (y, r))
      = qMargin G x * (condW G x y * restW G l₀ x r) := by
  classical
  unfold iterQ restW condW
  congr 1
  rw [← Finset.mul_prod_erase (Finset.univ : Finset (Fin k))
    (fun l => (G.q.p (x, (Equiv.funSplitAt l₀ Y).symm (y, r) l) : ℝ) / qMargin G x)
    (Finset.mem_univ l₀)]
  congr 1
  · rw [funSplitAt_symm_self]
  · rw [Finset.prod_subtype (Finset.univ.erase l₀) (p := fun l : Fin k => l ≠ l₀)
      (fun l => by simp [Finset.mem_erase])]
    exact Finset.prod_congr rfl fun j _ => by
      rw [funSplitAt_symm_of_ne (i₀ := l₀) y r j.2]

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
/-- **The tower property for the iterated question distribution.**  Averaging a function of the
whole tuple `(W_1, …, W_k)` against `iterQ` is: average over the other `k − 1` sets, then over
`W_{l₀}` from the conditional distribution given `U`.

This is the `W`-half of the fixing step of §3.2.1.  The inner weight `condW G x` depends on `x`,
which is why the quantity being fixed is a function of `U`. -/
theorem sum_iterQ_split (G : ProjectionGame X Y A B) {k : ℕ} (l₀ : Fin k) (x : X)
    (F : (Fin k → Y) → ℝ) :
    (∑ yv : Fin k → Y, iterQ G x yv * F yv)
      = qMargin G x * ∑ r : {l : Fin k // l ≠ l₀} → Y, restW G l₀ x r *
          ∑ y : Y, condW G x y * F ((Equiv.funSplitAt l₀ Y).symm (y, r)) := by
  classical
  have hre : (∑ yv : Fin k → Y, iterQ G x yv * F yv)
      = ∑ p : Y × ({l : Fin k // l ≠ l₀} → Y),
          iterQ G x ((Equiv.funSplitAt l₀ Y).symm p)
            * F ((Equiv.funSplitAt l₀ Y).symm p) :=
    (Equiv.sum_comp (Equiv.funSplitAt l₀ Y).symm
      (fun yv : Fin k → Y => iterQ G x yv * F yv)).symm
  rw [hre, Fintype.sum_prod_type]
  have hpt : ∀ (y : Y) (r : {l : Fin k // l ≠ l₀} → Y),
      iterQ G x ((Equiv.funSplitAt l₀ Y).symm (y, r))
          * F ((Equiv.funSplitAt l₀ Y).symm (y, r))
        = qMargin G x * (restW G l₀ x r *
            (condW G x y * F ((Equiv.funSplitAt l₀ Y).symm (y, r)))) := by
    intro y r
    rw [iterQ_funSplit]
    ring
  rw [Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun r _ => hpt y r]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]

end Dist

end

end Hardness.HastadKhot
