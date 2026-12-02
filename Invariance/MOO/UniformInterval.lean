import Invariance.MOO.LinearRademacher
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Order.UpperLower
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Sharp affine Bonami inequality for the uniform interval

This file proves the sharp Bonami inequality `‖a + (q-1)^{-1/2} b U‖_q ≤ ‖a + b U‖_2` (`q > 2`) for
`U` uniform on `[-√3, √3]`, the case of the uniform distribution in the Bonami–Beckner theorem as
stated by Mossel–O'Donnell–Oleszkiewicz (Section 3.2) and by Mossel ("Gaussian bounds for noise
correlation of functions", Theorem 3.16) (`uniformInterval_affine_bonami`). The proof writes `U` as
the limit of the binary Rademacher series `∑ᵢ 2^{i-n} √3 εᵢ`, applies the inequality for finite
Rademacher series from `Invariance.MOO.LinearRademacher`, and passes to the limit through midpoint
Riemann sums of the interval integral.
-/

open scoped BigOperators Pointwise Topology

namespace Boolean.Cube

noncomputable section

/-- The canonical binary-index equivalence for the Boolean cube. -/
noncomputable def cubeFinEquiv (n : ℕ) : Ω (Fin n) ≃ Fin (2 ^ n) :=
  (Equiv.piCongrRight (fun _ : Fin n => finTwoEquiv.symm)).trans
    finFunctionFinEquiv

lemma sgn_eq_one_sub_two_finTwo (b : Bool) :
    sgn b = 1 - 2 * (finTwoEquiv.symm b : Fin 2).val := by
  cases b <;> norm_num [sgn, finTwoEquiv]

lemma sum_two_pow_fin (n : ℕ) :
    (∑ i : Fin n, (2 : ℝ) ^ (i : ℕ)) = 2 ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num)]
  norm_num

/-- The dyadically weighted Rademacher series evaluates to the corresponding
midpoint of the variance-one interval. -/
lemma dyadic_linearRademacher_eq (n : ℕ) (x : Ω (Fin n)) :
    linearRademacher
        (fun i : Fin n =>
          -Real.sqrt 3 * (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ n) x =
      Real.sqrt 3 *
        (2 * ((cubeFinEquiv n x : Fin (2 ^ n)) : ℝ) / (2 : ℝ) ^ n +
          1 / (2 : ℝ) ^ n - 1) := by
  have hindex :
      ((cubeFinEquiv n x : Fin (2 ^ n)) : ℕ) =
        ∑ i : Fin n,
          (finTwoEquiv.symm (x i) : Fin 2).val * 2 ^ (i : ℕ) :=
    finFunctionFinEquiv_apply _
  unfold linearRademacher
  rw [show (∑ i : Fin n,
      (-Real.sqrt 3 * (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ n) * sgn (x i)) =
      (-Real.sqrt 3 / (2 : ℝ) ^ n) *
        ∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) * sgn (x i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring]
  simp_rw [sgn_eq_one_sub_two_finTwo, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib, sum_two_pow_fin]
  have hdigits :
      (∑ i : Fin n, (2 : ℝ) ^ (i : ℕ) *
          (2 * (finTwoEquiv.symm (x i) : Fin 2).val)) =
        2 * ((cubeFinEquiv n x : Fin (2 ^ n)) : ℝ) := by
    calc
      _ = ∑ i : Fin n, 2 *
          ((finTwoEquiv.symm (x i) : Fin 2).val *
            (2 : ℝ) ^ (i : ℕ)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 2 * ∑ i : Fin n,
          ((finTwoEquiv.symm (x i) : Fin 2).val : ℝ) *
            (2 : ℝ) ^ (i : ℕ) := by
        rw [Finset.mul_sum]
      _ = _ := by
        congr 1
        exact_mod_cast hindex.symm
  rw [hdigits]
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  ring

/-- Reindex the uniform Boolean average of the dyadic Rademacher series as an
exact midpoint average. -/
lemma avg_dyadic_linearRademacher_eq_fin_average (n : ℕ) (G : ℝ → ℝ) :
    avg (fun x : Ω (Fin n) =>
      G (linearRademacher
        (fun i : Fin n =>
          -Real.sqrt 3 * (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ n) x)) =
      (∑ j : Fin (2 ^ n), G (Real.sqrt 3 *
        (2 * (j : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n - 1))) /
        (2 : ℝ) ^ n := by
  unfold avg
  have hsum :
      (∑ x : Ω (Fin n), G (linearRademacher
        (fun i : Fin n =>
          -Real.sqrt 3 * (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ n) x)) =
      ∑ j : Fin (2 ^ n), G (Real.sqrt 3 *
        (2 * (j : ℝ) / (2 : ℝ) ^ n + 1 / (2 : ℝ) ^ n - 1)) := by
    apply Fintype.sum_equiv (cubeFinEquiv n)
    intro x
    rw [dyadic_linearRademacher_eq]
  rw [hsum]
  simp [div_eq_mul_inv, mul_comm, mul_assoc]

end

end Boolean.Cube

namespace Invariance.MOO
section
namespace UniformInterval

open BoxIntegral.unitPartition Filter MeasureTheory Set Submodule

noncomputable section

local notation "L₁" =>
  span ℤ (Set.range (Pi.basisFun ℝ (Fin 1)))

/-- The one-dimensional lattice points in `[0,1)` with denominator `N`. -/
noncomputable def unitGrid (N : ℕ) : Set (Fin 1 → ℝ) :=
  Set.Ico 0 1 ∩ (N : ℝ)⁻¹ • L₁

/-- Send a finite index to its one-dimensional lattice point. -/
noncomputable def finToUnitGrid (N : ℕ) [NeZero N] (j : Fin N) :
    unitGrid N := by
  refine ⟨fun _ => (j : ℝ) / N, ?_⟩
  constructor
  · constructor
    · exact fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · rw [lt_iff_le_and_ne]
      constructor
      · intro i
        apply (div_le_one (Nat.cast_pos.mpr (NeZero.pos N))).mpr
        change ((j : ℕ) : ℝ) ≤ (N : ℝ)
        exact_mod_cast j.isLt.le
      · intro h
        have h0 := congr_fun h 0
        simp only [Pi.one_apply] at h0
        have hj : ((j : ℕ) : ℝ) = N := by
          apply_fun (fun z : ℝ => z * N) at h0
          field_simp [Nat.cast_ne_zero.mpr (NeZero.ne N)] at h0
          exact h0
        have : (j : ℕ) = N := by exact_mod_cast hj
        omega
  · apply mem_smul_span_iff.mpr
    intro i
    refine ⟨(j : ℤ), ?_⟩
    change ((j : ℕ) : ℝ) = (N : ℝ) * ((j : ℝ) / N)
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]

lemma finToUnitGrid_bijective (N : ℕ) [NeZero N] :
    Function.Bijective (finToUnitGrid N) := by
  constructor
  · intro j k h
    have h0 := congr_fun (congr_arg Subtype.val h) 0
    simp only [finToUnitGrid] at h0
    apply Fin.ext
    have hN : (N : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (NeZero.ne N)
    apply_fun (fun z : ℝ => z * N) at h0
    field_simp [hN] at h0
    exact_mod_cast h0
  · intro x
    obtain ⟨z, hz⟩ := (mem_smul_span_iff.mp x.2.2) 0
    change (z : ℝ) = (N : ℝ) * x.1 0 at hz
    have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
    have hx0 : (0 : ℝ) ≤ x.1 0 := x.2.1.1 0
    have hx1le : x.1 0 ≤ 1 :=
      (lt_iff_le_and_ne.mp x.2.1.2).1 0
    have hx1 : x.1 0 < 1 := by
      apply lt_of_le_of_ne hx1le
      intro heq
      apply (lt_iff_le_and_ne.mp x.2.1.2).2
      funext i
      fin_cases i
      simpa using heq
    have hz0R : (0 : ℝ) ≤ z := by rw [hz]; positivity
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz0R
    have hzNR : (z : ℝ) < N := by rw [hz]; nlinarith
    have hzN : z < (N : ℤ) := by exact_mod_cast hzNR
    let j : Fin N := ⟨z.toNat, by omega⟩
    refine ⟨j, Subtype.ext ?_⟩
    funext i
    fin_cases i
    dsimp [finToUnitGrid, j]
    have hzcast : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by
      norm_cast
      exact Int.toNat_of_nonneg hz0
    rw [hzcast, hz]
    apply (div_eq_iff (ne_of_gt hN)).mpr
    ring

/-- The exact equivalence between `Fin N` and the denominator-`N` lattice in
the one-dimensional unit interval. -/
noncomputable def finUnitGridEquiv (N : ℕ) [NeZero N] :
    Fin N ≃ unitGrid N :=
  Equiv.ofBijective (finToUnitGrid N) (finToUnitGrid_bijective N)

lemma piFinOne_Ico_eq_preimage :
    Set.Ico (0 : Fin 1 → ℝ) 1 =
      (fun x : Fin 1 → ℝ => x 0) ⁻¹' Set.Ico 0 1 := by
  ext x
  simp only [Set.mem_Ico, Set.mem_preimage]
  constructor
  · intro h
    refine ⟨h.1 0, ?_⟩
    have hle := (lt_iff_le_and_ne.mp h.2).1 0
    exact lt_of_le_of_ne hle fun heq =>
      (lt_iff_le_and_ne.mp h.2).2 (by
        funext i
        fin_cases i
        simpa using heq)
  · intro h
    constructor
    · intro i
      fin_cases i
      exact h.1
    · rw [lt_iff_le_and_ne]
      constructor
      · intro i
        fin_cases i
        exact h.2.le
      · intro heq
        have := congr_fun heq 0
        simp only [Pi.one_apply] at this
        exact h.2.ne this

/-- Left lattice averages of a continuous function converge to its integral
on the one-dimensional unit interval. -/
theorem tendsto_fin_sum_div_atTop_integral_pi
    (F : (Fin 1 → ℝ) → ℝ) (hF : Continuous F) :
    Tendsto (fun N : ℕ =>
      (∑ j : Fin N, F (fun _ => (j : ℝ) / N)) / N)
      atTop (nhds (∫ x in Set.Ico (0 : Fin 1 → ℝ) 1, F x)) := by
  have hs₁ : Bornology.IsBounded
      (Set.Ico (0 : Fin 1 → ℝ) 1) := by
    apply (isCompact_Icc :
      IsCompact (Set.Icc (0 : Fin 1 → ℝ) 1)).isBounded.subset
    exact Set.Ico_subset_Icc_self
  have hs₂ : MeasurableSet
      (Set.Ico (0 : Fin 1 → ℝ) 1) := by
    rw [piFinOne_Ico_eq_preimage]
    exact measurableSet_Ico.preimage (measurable_pi_apply 0)
  have hs₃ : volume
      (frontier (Set.Ico (0 : Fin 1 → ℝ) 1)) = 0 :=
    (Set.ordConnected_Ico
      (a := (0 : Fin 1 → ℝ)) (b := 1)).null_frontier
  apply (tendsto_tsum_div_pow_atTop_integral
    (Set.Ico (0 : Fin 1 → ℝ) 1) F hF hs₁ hs₂ hs₃).congr'
  filter_upwards [eventually_gt_atTop 0] with N hN
  let : NeZero N := ⟨Nat.ne_of_gt hN⟩
  let e : Fin N ≃ ↑(Set.Ico (0 : Fin 1 → ℝ) 1 ∩
      (N : ℝ)⁻¹ • L₁) := finUnitGridEquiv N
  let : Fintype ↑(Set.Ico (0 : Fin 1 → ℝ) 1 ∩
      (N : ℝ)⁻¹ • L₁) := Fintype.ofEquiv (Fin N) e
  have hsum :
      (∑ j : Fin N, F (fun _ => (j : ℝ) / N)) =
        ∑ x : ↑(Set.Ico (0 : Fin 1 → ℝ) 1 ∩
          (N : ℝ)⁻¹ • L₁), F x :=
    Fintype.sum_equiv e _ _ (fun j => rfl)
  rw [tsum_fintype, ← hsum]
  simp

/-- The midpoint and left lattice averages of a continuous function have
vanishing difference. -/
lemma tendsto_midpoint_sub_left_zero
    (F : ℝ → ℝ) (hF : Continuous F) :
    Tendsto (fun N : ℕ =>
      (∑ j : Fin N, F (((j : ℝ) + 1 / 2) / N)) / N -
        (∑ j : Fin N, F ((j : ℝ) / N)) / N)
      atTop (nhds 0) := by
  have huc : UniformContinuousOn F (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hF.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := huc (ε / 2) (half_pos hε)
  have hgap : Tendsto
      (fun N : ℕ => (1 / 2 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ N : ℕ in atTop,
      (1 / 2 : ℝ) / (N : ℝ) < δ :=
    hgap.eventually_lt_const hδ
  filter_upwards [hevent, eventually_gt_atTop 0] with N hNδ hN
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hterm : ∀ j : Fin N,
      dist (F (((j : ℝ) + 1 / 2) / N)) (F ((j : ℝ) / N)) ≤
        ε / 2 := by
    intro j
    apply hmod
    · constructor
      · positivity
      · apply (div_le_one hNR).mpr
        have hj : ((j : ℕ) : ℝ) + 1 ≤ N := by
          exact_mod_cast j.isLt
        nlinarith
    · constructor
      · positivity
      · exact (div_le_one hNR).mpr (by
          change ((j : ℕ) : ℝ) ≤ (N : ℝ)
          exact_mod_cast j.isLt.le)
    · rw [Real.dist_eq]
      have hgap_nonneg : (0 : ℝ) ≤ (1 / 2) / N := by positivity
      rw [show (((j : ℝ) + 1 / 2) / N - (j : ℝ) / N) =
        (1 / 2 : ℝ) / N by ring, abs_of_nonneg hgap_nonneg]
      exact hNδ.le
  rw [Real.dist_eq, sub_zero]
  have hrewrite :
      (∑ j : Fin N, F (((j : ℝ) + 1 / 2) / N)) / N -
          (∑ j : Fin N, F ((j : ℝ) / N)) / N =
        (∑ j : Fin N, (F (((j : ℝ) + 1 / 2) / N) -
          F ((j : ℝ) / N))) / N := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hrewrite, abs_div, abs_of_pos hNR]
  calc
    |∑ j : Fin N, (F (((j : ℝ) + 1 / 2) / N) -
        F ((j : ℝ) / N))| / N ≤
        (∑ j : Fin N, |F (((j : ℝ) + 1 / 2) / N) -
          F ((j : ℝ) / N)|) / N := by
      gcongr
      simpa only [Real.norm_eq_abs] using norm_sum_le
        (Finset.univ : Finset (Fin N))
        (fun j => F (((j : ℝ) + 1 / 2) / N) - F ((j : ℝ) / N))
    _ ≤ (∑ _j : Fin N, ε / 2) / N := by
      gcongr with j
      simpa [Real.dist_eq] using hterm j
    _ = ε / 2 := by simp [hN.ne']
    _ < ε := half_lt_self hε

/-- Midpoint Riemann sums converge to the unit-interval integral, expressed
on the one-coordinate product space used by the lattice theorem. -/
theorem tendsto_midpoint_sum_div_atTop_integral_pi
    (F : ℝ → ℝ) (hF : Continuous F) :
    Tendsto (fun N : ℕ =>
      (∑ j : Fin N, F (((j : ℝ) + 1 / 2) / N)) / N)
      atTop (nhds (∫ x in Set.Ico (0 : Fin 1 → ℝ) 1, F (x 0))) := by
  have hleft := tendsto_fin_sum_div_atTop_integral_pi
    (fun x : Fin 1 → ℝ => F (x 0)) (hF.comp (continuous_apply 0))
  have h := hleft.add (tendsto_midpoint_sub_left_zero F hF)
  simpa only [add_zero] using h.congr'
    (Filter.Eventually.of_forall (fun N => by ring))

/-- The exact dyadic Rademacher averages converge to the uniform
variance-one interval integral. -/
theorem tendsto_avg_dyadic_linearRademacher
    (G : ℝ → ℝ) (hG : Continuous G) :
    Tendsto (fun n : ℕ => Boolean.Cube.avg (fun x : Boolean.Cube.Ω (Fin n) =>
      G (Boolean.Cube.linearRademacher
        (fun i : Fin n =>
          -Real.sqrt 3 * (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ n) x)))
      atTop (nhds (∫ u in Set.Ico (0 : Fin 1 → ℝ) 1,
        G (Real.sqrt 3 * (2 * u 0 - 1)))) := by
  let F : ℝ → ℝ := fun u => G (Real.sqrt 3 * (2 * u - 1))
  have hF : Continuous F := by fun_prop
  have hmid := (tendsto_midpoint_sum_div_atTop_integral_pi F hF).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by norm_num))
  apply hmid.congr'
  filter_upwards with n
  rw [Boolean.Cube.avg_dyadic_linearRademacher_eq_fin_average]
  simp only [Function.comp_apply, Nat.cast_pow, Nat.cast_ofNat]
  apply congrArg (fun z : ℝ => z / (2 : ℝ) ^ n)
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [F]
  congr 2
  ring

/-- The sharp affine Bonami inequality for the variance-one uniform law on `[-√3, √3]`, written as
the pushforward of Lebesgue measure on `[0, 1)` under `u ↦ √3 (2u - 1)`: for `q > 2`,
`‖a + (q-1)^{-1/2} b U‖_q ≤ ‖a + b U‖_2`. -/
theorem uniformInterval_affine_bonami
    {q : ℝ} (hq : 2 < q) (a b : ℝ) :
    (∫ u in Set.Ico (0 : Fin 1 → ℝ) 1,
      |a + (q - 1) ^ (-(1 / 2 : ℝ)) * b *
        (Real.sqrt 3 * (2 * u 0 - 1))| ^ q) ^ (1 / q) ≤
      (∫ u in Set.Ico (0 : Fin 1 → ℝ) 1,
        |a + b * (Real.sqrt 3 * (2 * u 0 - 1))| ^ (2 : ℝ)) ^
          ((1 : ℝ) / 2) := by
  let c : (n : ℕ) → Fin n → ℝ := fun n i =>
    -Real.sqrt 3 * (2 : ℝ) ^ (i : ℕ) / (2 : ℝ) ^ n
  let Gq : ℝ → ℝ := fun z =>
    |a + (q - 1) ^ (-(1 / 2 : ℝ)) * b * z| ^ q
  let G2 : ℝ → ℝ := fun z => |a + b * z| ^ (2 : ℝ)
  have hGq : Continuous Gq := by
    apply Continuous.rpow_const
    · fun_prop
    · intro z
      exact Or.inr (le_of_lt (lt_trans (by norm_num) hq))
  have hG2 : Continuous G2 := by
    apply Continuous.rpow_const
    · fun_prop
    · intro z
      exact Or.inr (by norm_num)
  have hqMoment := tendsto_avg_dyadic_linearRademacher Gq hGq
  have h2Moment := tendsto_avg_dyadic_linearRademacher G2 hG2
  have hqRoot := hqMoment.rpow_const (p := 1 / q) (Or.inr (by
    have hq0 : 0 < q := lt_trans (by norm_num) hq
    exact (one_div_pos.mpr hq0).le))
  have h2Root := h2Moment.rpow_const (p := (1 : ℝ) / 2)
    (Or.inr (by norm_num))
  apply le_of_tendsto_of_tendsto hqRoot h2Root
  filter_upwards with n
  simpa [c, Gq, G2] using
    (linearRademacher_affine_bonami hq a b (c n))

end

end UniformInterval
end
end Invariance.MOO
