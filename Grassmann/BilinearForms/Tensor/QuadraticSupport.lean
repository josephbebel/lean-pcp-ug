import Grassmann.BilinearForms.RankOne.MatrixSpace
import Grassmann.BilinearForms.PhaseKernel.SubgroupVariance

/-!
# Support of binary quadratic minors

This file proves a degree-two support estimate: if `a, b, c, d` are linear functionals on a finite
`F₂`-vector space and the minor `a d + b c` is nonzero at some point, then it is nonzero on at
least a quarter of the space (`quarter_le_avg_binaryQuadraticMinor_ne_zero_indicator`). The proof
differentiates once: the derivative in a direction `h` with nonzero minor is an affine functional
with nonzero constant term, hence nonzero on at least half the space. The file also shows that a
binary matrix has rank at least two exactly when some `2 × 2` minor is nonzero.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- The `2 × 2` determinant `a x · d x + b x · c x` of four linear functionals (in characteristic
two). -/
def binaryQuadraticMinor {V : Type*} [AddCommGroup V] [Module F2 V]
    (a b c d : V →ₗ[F2] F2) (x : V) : F2 :=
  a x * d x + b x * c x

/-- Polarization of a binary quadratic minor: `Q(x + h) + Q(x)` is the linear functional
`d(h) a + a(h) d + c(h) b + b(h) c` at `x`, plus `Q(h)`. -/
theorem binaryQuadraticMinor_add {V : Type*} [AddCommGroup V] [Module F2 V]
    (a b c d : V →ₗ[F2] F2) (x h : V) :
    binaryQuadraticMinor a b c d (x + h) +
        binaryQuadraticMinor a b c d x =
      ((d h) • a + (a h) • d + (c h) • b + (b h) • c) x +
        binaryQuadraticMinor a b c d h := by
  simp only [binaryQuadraticMinor, map_add, LinearMap.add_apply,
    LinearMap.smul_apply]
  ring_nf
  simp [mul_two, f2_add_self]

/-- For a linear functional `L` and `c ≠ 0`, the affine function `L + c` is nonzero on at least
half the space: it is balanced if `L ≠ 0` and identically `1` if `L = 0`. -/
theorem half_le_avg_affineLinear_ne_zero_indicator
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (L : V →ₗ[F2] F2) (c : F2) (hc : c ≠ 0) :
    1 / 2 ≤ Probability.avg (fun x : V =>
      if L x + c ≠ 0 then (1 : ℝ) else 0) := by
  have hcOne : c = 1 := by
    rcases f2_eq_zero_or_one c with hzero | hone
    · exact (hc hzero).elim
    · exact hone
  by_cases hL : L = 0
  · simp [hL, hcOne, Probability.avg_const]
    norm_num
  · obtain ⟨y, hy⟩ : ∃ y : V, L y ≠ 0 := by
      by_contra h
      push Not at h
      apply hL
      ext x
      exact h x
    have hyOne : L y = 1 := by
      rcases f2_eq_zero_or_one (L y) with hzero | hone
      · exact (hy hzero).elim
      · exact hone
    let indicator : V → ℝ := fun x =>
      if L x + c ≠ 0 then 1 else 0
    have hpair : ∀ x : V, indicator (x + y) + indicator x = 1 := by
      intro x
      rcases f2_eq_zero_or_one (L x) with hx | hx <;>
        simp [indicator, map_add, hx, hyOne, hcOne, f2_add_self]
    have havgPair : Probability.avg (fun x : V => indicator (x + y) + indicator x) = 1 := by
      rw [show (fun x : V => indicator (x + y) + indicator x) = fun _ => 1 by
        funext x
        exact hpair x]
      exact Probability.avg_const 1
    rw [Probability.avg_add, avg_add_right y indicator] at havgPair
    change 1 / 2 ≤ Probability.avg indicator
    linarith

/-- Determinant form of the quadratic support bound: if a binary quadratic `2 × 2` minor is nonzero
somewhere, then it is nonzero on at least one quarter of the ambient finite vector space. -/
theorem quarter_le_avg_binaryQuadraticMinor_ne_zero_indicator
    {V : Type*} [AddCommGroup V] [Module F2 V] [Fintype V]
    (a b c d : V →ₗ[F2] F2) (h : V)
    (hh : binaryQuadraticMinor a b c d h ≠ 0) :
    1 / 4 ≤ Probability.avg (fun x : V =>
      if binaryQuadraticMinor a b c d x ≠ 0 then (1 : ℝ) else 0) := by
  let L : V →ₗ[F2] F2 :=
    (d h) • a + (a h) • d + (c h) • b + (b h) • c
  let support : V → ℝ := fun x =>
    if binaryQuadraticMinor a b c d x ≠ 0 then 1 else 0
  let derivativeSupport : V → ℝ := fun x =>
    if L x + binaryQuadraticMinor a b c d h ≠ 0 then 1 else 0
  have hderivative : ∀ x : V,
      binaryQuadraticMinor a b c d (x + h) +
          binaryQuadraticMinor a b c d x =
        L x + binaryQuadraticMinor a b c d h := by
    intro x
    exact binaryQuadraticMinor_add a b c d x h
  have hpoint : ∀ x : V,
      derivativeSupport x ≤ support (x + h) + support x := by
    intro x
    by_cases hx : binaryQuadraticMinor a b c d x = 0
    · by_cases hy : binaryQuadraticMinor a b c d (x + h) = 0
      · have hderivZero : L x + binaryQuadraticMinor a b c d h = 0 := by
          rw [← hderivative x, hx, hy, add_zero]
        simp [derivativeSupport, support, hx, hy, hderivZero]
      · by_cases hz : L x + binaryQuadraticMinor a b c d h = 0 <;>
          simp [derivativeSupport, support, hx, hy, hz]
    · by_cases hy : binaryQuadraticMinor a b c d (x + h) = 0 <;>
        by_cases hz : L x + binaryQuadraticMinor a b c d h = 0 <;>
          simp [derivativeSupport, support, hx, hy, hz]
  have hhalf : 1 / 2 ≤ Probability.avg derivativeSupport := by
    exact half_le_avg_affineLinear_ne_zero_indicator L
      (binaryQuadraticMinor a b c d h) hh
  have havgPoint := Probability.avg_le_avg hpoint
  have htranslate : Probability.avg (fun x : V => support (x + h)) = Probability.avg support :=
    avg_add_right h support
  rw [Probability.avg_add, htranslate] at havgPoint
  change 1 / 4 ≤ Probability.avg support
  linarith

/-- The `2 × 2` minor of a binary matrix in rows `i, i'` and columns `k, k'`. -/
def binaryMatrixMinor {p q : ℕ} (A : MatrixSpace p q)
    (i i' : Fin p) (k k' : Fin q) : F2 :=
  A i k * A i' k' + A i k' * A i' k

/-- A nonzero binary `2 × 2` minor certifies matrix rank at least two. -/
theorem two_le_rank_of_binaryMatrixMinor_ne_zero {p q : ℕ}
    (A : MatrixSpace p q) (i i' : Fin p) (k k' : Fin q)
    (hminor : binaryMatrixMinor A i i' k k' ≠ 0) :
    2 ≤ A.rank := by
  by_contra hrank
  have hrankLe : A.rank ≤ 1 := by omega
  by_cases hA : A = 0
  · subst A
    simp [binaryMatrixMinor] at hminor
  · obtain ⟨u, v, hu, hv, hfactor⟩ :=
      exists_outerProduct_eq_of_rank_le_one A hA hrankLe
    rw [hfactor] at hminor
    apply hminor
    simp only [binaryMatrixMinor, outerProduct]
    ring_nf
    simp [mul_two, f2_add_self]

/-- Every binary matrix of rank at least two has a nonzero `2 × 2` minor. -/
theorem exists_binaryMatrixMinor_ne_zero_of_two_le_rank {p q : ℕ}
    (A : MatrixSpace p q) (hrank : 2 ≤ A.rank) :
    ∃ i i' : Fin p, ∃ k k' : Fin q,
      binaryMatrixMinor A i i' k k' ≠ 0 := by
  have hA : A ≠ 0 := by
    intro hzero
    rw [hzero] at hrank
    simp at hrank
  obtain ⟨i₀, k₀, hpivot⟩ : ∃ i k, A i k ≠ 0 := by
    by_contra h
    push Not at h
    apply hA
    ext i k
    exact h i k
  have hpivotOne : A i₀ k₀ = 1 := by
    rcases f2_eq_zero_or_one (A i₀ k₀) with hzero | hone
    · exact (hpivot hzero).elim
    · exact hone
  by_contra hexists
  push Not at hexists
  have hfactor : A = outerProduct (fun i => A i k₀) (fun k => A i₀ k) := by
    ext i k
    have hminor := hexists i₀ i k₀ k
    simp only [binaryMatrixMinor] at hminor
    rw [hpivotOne, one_mul] at hminor
    have heq := (f2_add_eq_zero_iff_eq
      (A i k) (A i₀ k * A i k₀)).mp hminor
    simpa [outerProduct, mul_comm] using heq
  have hrankLe : A.rank ≤ 1 := by
    rw [hfactor]
    exact rank_outerProduct_le_one _ _
  omega

end
end Grassmann.BilinearForms
