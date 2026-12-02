import Invariance.FKMW.CDF.MainIntro
import Slice.Harmonic.Extension.DegreeBound
import Invariance.FKMW.Projection.Harmonic
import Slice.Harmonic.Polynomial.Uniqueness
import Invariance.FKMW.Applications.SmallBall.Normalize
import Slice.MeanCoordIndicator

/-!
# Theorem 1.1 (CDF distance) with the printed hypothesis `Var f ≤ 1`

Theorem 1.1 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the slice* (CCC 2016),
the CDF-distance theorem of the introduction, assumes only `Var f ≤ 1` and `Inf_i f ≤ τ` with
`τ = τ(ε, d)`. As printed, the statement is false (`ERRATA.md` E125).

## The counterexample (`not_cdfDistanceMainVarLeOne`)

Take `p = 1/2`, `n = 2k`, `r = k`, a coordinate `i₀`, and a scale `c > 0`:
`f_c(S) = c · (1[i₀ ∈ S] - r/n)`. This is a degree-`1` function; its harmonic extension is
`F_c(x) = c · (x_{i₀} - (∑_j x_j)/n) = (c/n) ∑_j (x_{i₀} - x_j)`.

* `Var f_c ≤ c²` and every slice influence of `f_c` is at most `c²`, so for `c² ≤ min τ 1` all the
  hypotheses of the printed theorem hold, for every `n`.
* On the slice, `f_c = ± c/2`, and `Pr_ν[f_c ≤ -c/2] = Pr[i₀ ∉ S] = 1/2`.
* On the cube, `F_c(x) ≤ -c/2` iff `x_{i₀} = 0` and `#{j : x_j = 1} ≥ k`; flipping every coordinate
  except `i₀` shows this has probability exactly `1/2 · 1/2 = 1/4` under `μ_{1/2}`.

So the CDF distance at `σ = -c/2` is exactly `1/4`, independently of `n` and of `c`. CDF distance is
scale invariant while the influence hypothesis is not: dividing by `c` recovers a function of
influence `Θ(1)`. The same happens for the strict CDF `Pr[f < σ]` used in the paper, at
`σ = -c/2 + c/(2n)`; see `not_cdfDistanceMainVarLeOne_strict`.

## Correct versions

* `cor_cdf_distance_main_relInf`: the paper's statement with the influence hypothesis made scale
  invariant, `Inf_i f ≤ τ · Var f` (no upper bound on `Var f` needed; `Var f = 0` allowed). When
  `Var f = 1` this is exactly the hypothesis of the paper.
* `cor_cdf_distance_main_varLeOne`: the paper's hypotheses `Var f ≤ 1`, `Inf_i f ≤ τ`, with an
  additional variance floor `v₀ ≤ Var f`, `τ = τ(p, ε, d, v₀)`. The counterexample shows that a
  dependence on such a floor (or some equivalent) is unavoidable.

Both are derived from `cor_cdf_distance_main` (`Var f = 1`) by scaling. The CDF here is the
non-strict `Pr[f ≤ σ]` (`cdfIndicator`) at the cube endpoint, as in `cor_cdf_distance_main`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real

noncomputable section

section

section
open Slice Probability Boolean

open _root_.Finset

/-! ### The harmonic extension of the counterexample -/

/-- The coordinate difference `x_i - x_j` is the harmonic extension of `1[i ∈ S] - 1[j ∈ S]`. -/
lemma isHarmonicExtension_coordIndicator_sub {n r : ℕ} (hr : 0 < r) (hrn : r < n)
    (i j : Fin n) :
    IsHarmonicExtension (fun S : Slice n r => coordIndicator i S - coordIndicator j S)
      (cubeCoordDiff i j) where
  agree_on_slice S := by simp [cubeCoordDiff, coordIndicator]
  multilinear := cubeCoordDiff_isMultilinear i j
  harmonic := cubeCoordDiff_isHarmonic i j
  degree_le := by
    refine ⟨toMultilinearPoly (cubeCoordDiff i j), ?_, ?_⟩
    · intro S hS
      apply toMultilinearPoly_cubeCoordDiff_hasDegreeAtMost_one i j S
      have : 1 ≤ min r (n - r) := by omega
      omega
    · exact toMultilinearPoly_eval_eq_of_multilinear (cubeCoordDiff_isMultilinear i j)

/-- The counterexample function `f_c(S) = c · (1[i₀ ∈ S] - r/n)` on the slice. -/
def cdfCounterFn (n r : ℕ) (i₀ : Fin n) (c : ℝ) : Slice n r → ℝ :=
  fun S => c * (coordIndicator i₀ S - (r : ℝ) / n)

lemma sum_coordIndicator {n r : ℕ} (S : Slice n r) :
    ∑ j : Fin n, coordIndicator j S = (r : ℝ) := by
  classical
  simp only [coordIndicator]
  rw [Finset.sum_boole]
  simp [S.2]

lemma cdfCounterFn_eq_sum {n r : ℕ} (hn : 0 < n) (i₀ : Fin n) (c : ℝ) :
    cdfCounterFn n r i₀ c =
      ∑ j : Fin n, (c / n) • (fun S : Slice n r => coordIndicator i₀ S - coordIndicator j S) := by
  funext S
  simp only [cdfCounterFn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_coordIndicator]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma harmonicExtension_cdfCounterFn {n r : ℕ} (hr : 0 < r) (hrn : r < n) (i₀ : Fin n)
    (c : ℝ) (x : Fin n → ℝ) :
    harmonicExtension (cdfCounterFn n r i₀ c) x = c * (x i₀ - (∑ j, x j) / n) := by
  classical
  have hn : 0 < n := by omega
  rw [cdfCounterFn_eq_sum hn, harmonicExtension_sum_smul hrn.le]
  have hext : ∀ j : Fin n,
      harmonicExtension (fun S : Slice n r => coordIndicator i₀ S - coordIndicator j S) =
        cubeCoordDiff i₀ j := fun j =>
    harmonicExtension_unique hrn.le _ _ _ (harmonicExtension_spec _)
      (isHarmonicExtension_coordIndicator_sub hr hrn i₀ j)
  simp only [hext, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cubeCoordDiff]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

lemma harmonicExtensionBool_cdfCounterFn {n r : ℕ} (hr : 0 < r) (hrn : r < n) (i₀ : Fin n)
    (c : ℝ) (x : Fin n → Bool) :
    harmonicExtensionBool (cdfCounterFn n r i₀ c) x =
      c * (boolToReal x i₀ - (∑ j, boolToReal x j) / n) :=
  harmonicExtension_cdfCounterFn hr hrn i₀ c (boolToReal x)

/-! ### The hypotheses of the printed theorem hold -/

lemma cdfCounterFn_mem_polyFilt {n r : ℕ} (i₀ : Fin n) (c : ℝ) :
    cdfCounterFn n r i₀ c ∈ Slice.Fourier.polyFilt n r 1 := by
  classical
  rw [Slice.polyFilt_eq_indicatorSpanLe]
  have hdecomp : cdfCounterFn n r i₀ c =
      c • indicatorMonomial (m := n) (k := r) {i₀} -
        (c * r / n) • indicatorMonomial (m := n) (k := r) ∅ := by
    funext S
    simp only [cdfCounterFn, coordIndicator, indicatorMonomial, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Finset.singleton_subset_iff, Finset.empty_subset, ite_true]
    ring
  rw [hdecomp]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · exact Submodule.subset_span ⟨{i₀}, by simp, rfl⟩
  · exact Submodule.subset_span ⟨∅, by simp, rfl⟩

lemma degreeProj_cdfCounterFn {n r : ℕ} (hr : 0 < r) (hrn : r < n) (i₀ : Fin n) (c : ℝ)
    (s : ℕ) (hs : 1 < s) : degreeProj s (cdfCounterFn n r i₀ c) = 0 :=
  degreeProj_eq_zero_of_mem_polyFilt_of_gt hr hrn _ (cdfCounterFn_mem_polyFilt i₀ c) hs

lemma sq_cdfCounterFn_sub_le {n r : ℕ} (i₀ : Fin n) (c : ℝ) (S T : Slice n r) :
    (cdfCounterFn n r i₀ c S - cdfCounterFn n r i₀ c T) ^ 2 ≤ c ^ 2 := by
  simp only [cdfCounterFn, coordIndicator]
  split_ifs <;> nlinarith [sq_nonneg c]

lemma sq_cdfCounterFn_le {n r : ℕ} (hrn : r ≤ n) (i₀ : Fin n) (c : ℝ) (S : Slice n r) :
    cdfCounterFn n r i₀ c S ^ 2 ≤ c ^ 2 := by
  have hn : 0 < n := Nat.lt_of_lt_of_le (Fin.pos i₀) le_rfl
  have h0 : 0 ≤ (r : ℝ) / n := by positivity
  have h1 : (r : ℝ) / n ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hrn
  simp only [cdfCounterFn, coordIndicator]
  split_ifs
  · nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) h0, mul_nonneg (sq_nonneg c) (sub_nonneg.2 h1)]
  · nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) h0, mul_nonneg (sq_nonneg c) (sub_nonneg.2 h1)]

lemma pairwiseSliceInfluence_cdfCounterFn_le {n r : ℕ} (hrn : r ≤ n) (i₀ : Fin n) (c : ℝ)
    (i j : Fin n) : pairwiseSliceInfluence (cdfCounterFn n r i₀ c) i j ≤ c ^ 2 := by
  classical
  have := nonempty_slice_of_le hrn
  unfold pairwiseSliceInfluence
  apply avg_le_of_forall_le
  intro S
  split_ifs
  · exact sq_cdfCounterFn_sub_le i₀ c _ _
  · exact sq_cdfCounterFn_sub_le i₀ c _ _
  · positivity

lemma sliceInfluence_cdfCounterFn_le {n r : ℕ} (hrn : r ≤ n) (i₀ : Fin n) (c : ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) (cdfCounterFn n r i₀ c) i ≤ c ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos i₀
  unfold sliceInfluence
  have hsum : ∑ j : Fin n, pairwiseSliceInfluence (cdfCounterFn n r i₀ c) i j ≤ n * c ^ 2 := by
    calc ∑ j : Fin n, pairwiseSliceInfluence (cdfCounterFn n r i₀ c) i j
        ≤ ∑ _j : Fin n, c ^ 2 :=
          Finset.sum_le_sum fun j _ => pairwiseSliceInfluence_cdfCounterFn_le hrn i₀ c i j
      _ = n * c ^ 2 := by simp
  rw [one_div, inv_mul_le_iff₀ hn]
  exact hsum

lemma var_cdfCounterFn_le {n r : ℕ} (hrn : r ≤ n) (i₀ : Fin n) (c : ℝ) :
    avg (fun S : Slice n r => cdfCounterFn n r i₀ c S ^ 2) - (avg (cdfCounterFn n r i₀ c)) ^ 2
      ≤ c ^ 2 := by
  have := nonempty_slice_of_le hrn
  have h := avg_le_of_forall_le (fun S => sq_cdfCounterFn_le hrn i₀ c S)
  nlinarith [sq_nonneg (avg (cdfCounterFn n r i₀ c))]

/-! ### The two CDFs at `σ = -c/2`, `n = 2k`, `r = k` -/

/-- On the slice with `r/n = 1/2`, `Pr_ν[f_c ≤ -c/2] = 1/2`. -/
lemma avg_cdfIndicator_cdfCounterFn {n r : ℕ} (hr : 0 < r) (hrn : r ≤ n) (i₀ : Fin n) {c : ℝ}
    (hc : 0 < c) (hrn2 : (r : ℝ) / n = 1 / 2) :
    avg (fun S : Slice n r => cdfIndicator (-c / 2) (cdfCounterFn n r i₀ c S)) = 1 / 2 := by
  have := nonempty_slice_of_le hrn
  have hpt : (fun S : Slice n r => cdfIndicator (-c / 2) (cdfCounterFn n r i₀ c S)) =
      fun S => 1 - coordIndicator i₀ S := by
    funext S
    simp only [cdfIndicator, cdfCounterFn, coordIndicator, hrn2]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith) | ring
  rw [hpt, avg_sub, avg_const]
  have := mean_coordIndicator (n := n) (m := r) hr hrn i₀
  unfold mean at this
  rw [this, hrn2]; norm_num

/-- The flip of every coordinate except `i₀`. -/
def cdfFlipExcept {n : ℕ} (i₀ : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j = i₀ then x j else !x j

lemma cdfFlipExcept_involutive {n : ℕ} (i₀ : Fin n) : Function.Involutive (cdfFlipExcept i₀) := by
  intro x; funext j; by_cases h : j = i₀ <;> simp [cdfFlipExcept, h]

/-- The flip of the coordinate `i₀` alone. -/
def cdfFlipAt {n : ℕ} (i₀ : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i₀ (!x i₀)

lemma cdfFlipAt_involutive {n : ℕ} (i₀ : Fin n) : Function.Involutive (cdfFlipAt i₀) := by
  intro x; funext j; by_cases h : j = i₀
  · subst h; simp [cdfFlipAt]
  · simp [cdfFlipAt, h]

lemma sum_boolToReal_cdfFlipExcept {n : ℕ} (i₀ : Fin n) (x : Fin n → Bool) :
    ∑ j, boolToReal (cdfFlipExcept i₀ x) j + ∑ j, boolToReal x j =
      2 * boolToReal x i₀ + ((n : ℝ) - 1) := by
  classical
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ j : Fin n, boolToReal (cdfFlipExcept i₀ x) j + boolToReal x j =
      1 + (if j = i₀ then 2 * boolToReal x i₀ - 1 else 0) := by
    intro j
    by_cases h : j = i₀
    · subst h; simp [cdfFlipExcept, boolToReal]; split_ifs <;> norm_num
    · simp only [cdfFlipExcept, boolToReal, h, ite_false]
      cases x j <;> simp
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp; ring

lemma sum_boolToReal_nat {n : ℕ} (x : Fin n → Bool) :
    ∃ m : ℕ, ∑ j, boolToReal x j = (m : ℝ) :=
  ⟨∑ j, if x j then 1 else 0, by simp [boolToReal]⟩

/-- The cube event: `x_{i₀} = 0` and at least `k` ones. -/
def cubeEvent {n : ℕ} (k : ℕ) (i₀ : Fin n) (x : Fin n → Bool) : ℝ :=
  if x i₀ = false ∧ (k : ℝ) ≤ ∑ j, boolToReal x j then 1 else 0

lemma cubeEvent_add_cdfFlipExcept {k : ℕ} (i₀ : Fin (2 * k)) (x : Fin (2 * k) → Bool) :
    cubeEvent k i₀ x + cubeEvent k i₀ (cdfFlipExcept i₀ x) = if x i₀ = false then 1 else 0 := by
  have hsum := sum_boolToReal_cdfFlipExcept i₀ x
  obtain ⟨m, hm⟩ := sum_boolToReal_nat x
  have hfi : cdfFlipExcept i₀ x i₀ = x i₀ := by simp [cdfFlipExcept]
  unfold cubeEvent
  rw [hfi]
  rcases hx : x i₀ with _ | _
  · have hb : boolToReal x i₀ = 0 := by simp [boolToReal, hx]
    rw [hb, hm] at hsum
    push_cast at hsum
    have hm' : (∑ j, boolToReal (cdfFlipExcept i₀ x) j) = 2 * k - 1 - m := by linarith
    rw [hm', hm]
    by_cases hkm : k ≤ m
    · have h1 : ((k : ℝ) ≤ m) := by exact_mod_cast hkm
      have h2 : ¬ ((k : ℝ) ≤ 2 * k - 1 - m) := by
        intro h; have : (2 * (k:ℝ)) ≤ 2 * k - 1 := by linarith
        linarith
      simp [h1, h2]
    · have h1 : ¬ ((k : ℝ) ≤ m) := by exact_mod_cast hkm
      have hmk : m + 1 ≤ k := by omega
      have hmk' : (m : ℝ) + 1 ≤ k := by exact_mod_cast hmk
      have h2 : ((k : ℝ) ≤ 2 * k - 1 - m) := by linarith
      simp [h1, h2]
  · simp

lemma sum_cdfFlipAt_false {n : ℕ} (i₀ : Fin n) :
    ∑ x : Fin n → Bool, (if x i₀ = false then (1 : ℝ) else 0) = 2 ^ n / 2 := by
  classical
  have hinv := cdfFlipAt_involutive i₀
  have hcomp : ∑ x : Fin n → Bool, (if cdfFlipAt i₀ x i₀ = false then (1 : ℝ) else 0) =
      ∑ x : Fin n → Bool, (if x i₀ = false then (1 : ℝ) else 0) :=
    Equiv.sum_comp hinv.toPerm (fun x => if x i₀ = false then (1 : ℝ) else 0)
  have hadd : ∀ x : Fin n → Bool, (if x i₀ = false then (1 : ℝ) else 0) +
      (if cdfFlipAt i₀ x i₀ = false then (1 : ℝ) else 0) = 1 := by
    intro x; rcases hx : x i₀ with _ | _ <;> simp [cdfFlipAt, hx]
  have htot : ∑ x : Fin n → Bool, ((if x i₀ = false then (1 : ℝ) else 0) +
      (if cdfFlipAt i₀ x i₀ = false then (1 : ℝ) else 0)) = 2 ^ n := by
    simp only [hadd, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [Finset.sum_add_distrib, hcomp] at htot
  linarith

lemma sum_cubeEvent {k : ℕ} (i₀ : Fin (2 * k)) :
    ∑ x : Fin (2 * k) → Bool, cubeEvent k i₀ x = 2 ^ (2 * k) / 4 := by
  classical
  have hinv := cdfFlipExcept_involutive i₀
  have hcomp : ∑ x : Fin (2 * k) → Bool, cubeEvent k i₀ (cdfFlipExcept i₀ x) =
      ∑ x : Fin (2 * k) → Bool, cubeEvent k i₀ x :=
    Equiv.sum_comp hinv.toPerm (cubeEvent k i₀)
  have htot : ∑ x : Fin (2 * k) → Bool, (cubeEvent k i₀ x + cubeEvent k i₀ (cdfFlipExcept i₀ x)) =
      2 ^ (2 * k) / 2 := by
    simp only [cubeEvent_add_cdfFlipExcept]
    exact sum_cdfFlipAt_false i₀
  rw [Finset.sum_add_distrib, hcomp] at htot
  linarith

lemma cubeMeanP_half {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    cubeMeanP n (1 / 2) g = (∑ x, g x) / 2 ^ n := by
  unfold cubeMeanP
  have : ∀ x : Fin n → Bool, (∏ i : Fin n, if x i then (1 / 2 : ℝ) else (1 - 1 / 2)) =
      1 / 2 ^ n := by
    intro x
    have : ∀ i : Fin n, (if x i then (1 / 2 : ℝ) else (1 - 1 / 2)) = 1 / 2 := by
      intro i; split_ifs <;> norm_num
    rw [Finset.prod_congr rfl (fun i _ => this i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_div_pow]
  simp only [this, ← Finset.sum_mul]
  ring

/-- On the cube `μ_{1/2}`, `Pr[F_c ≤ -c/2] = 1/4`. -/
lemma cube_cdfIndicator_cdfCounterFn {k : ℕ} (hk : 0 < k) (i₀ : Fin (2 * k)) {c : ℝ}
    (hc : 0 < c) :
    endpointMean (n := 2 * k) (r := k) Endpoint.cube (1 / 2) (cdfCounterFn (2 * k) k i₀ c)
        (cdfIndicator (-c / 2)) = 1 / 4 := by
  have hpt : ∀ x : Fin (2 * k) → Bool,
      cdfIndicator (-c / 2) (harmonicExtensionBool (cdfCounterFn (2 * k) k i₀ c) x) =
        cubeEvent k i₀ x := by
    intro x
    rw [harmonicExtensionBool_cdfCounterFn hk (by omega) i₀ c x]
    obtain ⟨m, hm⟩ := sum_boolToReal_nat x
    have hn : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    unfold cdfIndicator cubeEvent
    rw [hm, hn]
    rcases hx : x i₀ with _ | _
    · have hb : boolToReal x i₀ = 0 := by simp [boolToReal, hx]
      rw [hb]
      have key : (c * (0 - (m : ℝ) / (2 * k)) ≤ -c / 2) ↔ ((k : ℝ) ≤ m) := by
        have ht : 0 < c / (2 * k) := by positivity
        rw [show c * (0 - (m : ℝ) / (2 * k)) = -(c / (2 * k) * m) by ring,
          show -c / 2 = -(c / (2 * k) * k) by field_simp, neg_le_neg_iff]
        exact mul_le_mul_iff_of_pos_left ht
      simp only [key, true_and]
    · have hb : boolToReal x i₀ = 1 := by simp [boolToReal, hx]
      rw [hb]
      have hmle : (m : ℝ) ≤ 2 * k := by
        rw [← hm]
        calc ∑ j, boolToReal x j ≤ ∑ _j : Fin (2 * k), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => by unfold boolToReal; split_ifs <;> norm_num
          _ = 2 * k := by simp
      have : ¬ (c * (1 - (m : ℝ) / (2 * k)) ≤ -c / 2) := by
        have : 0 ≤ 1 - (m : ℝ) / (2 * k) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact hmle
        intro h; nlinarith
      simp [this]
  unfold endpointMean
  rw [cubeMeanP_half]
  simp only [hpt, sum_cubeEvent]
  field_simp

/-! ### Refutation of the printed statement -/

/-- Theorem 1.1 as printed (with `Var f ≤ 1`), in the form of `cor_cdf_distance_main`: cube
endpoint, non-strict CDF `Pr[f ≤ σ]`, non-strict `≤ ε`. This proposition is false
(`not_cdfDistanceMainVarLeOne`). -/
def CdfDistanceMainVarLeOne : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ ε : ℝ, 0 < ε → ∀ d : ℕ,
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        1 / τ ≤ (n : ℝ) →
        avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ σ : ℝ,
          |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
              endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ)| ≤ ε

/-- **The counterexample family.** For every `τ > 0` there are `k > 0` with `2k ≥ 1/τ` and a
function `f = f_c` (`c > 0`) of degree `1` on `Slice (2k) k` with `Var f ≤ min τ 1` and all
influences at most `min τ 1`, and a threshold `σ` at which `Pr_ν[f ≤ σ] = 1/2` on the slice and
`Pr[F ≤ σ] = 1/4` under `μ_{1/2}`. -/
theorem cdf_distance_counterexample (τ : ℝ) (hτ : 0 < τ) :
    ∃ (k : ℕ) (f : Slice (2 * k) k → ℝ) (σ : ℝ), 0 < k ∧
      1 / τ ≤ ((2 * k : ℕ) : ℝ) ∧
      1 ≤ harmonicExtensionDegree f ∧
      (∀ s : ℕ, 1 < s → degreeProj s f = 0) ∧
      avg (fun S : Slice (2 * k) k => f S ^ 2) - (avg f) ^ 2 ≤ min τ 1 ∧
      (∀ i : Fin (2 * k), sliceInfluence (n := 2 * k) (r := k) f i ≤ min τ 1) ∧
      avg (fun S : Slice (2 * k) k => cdfIndicator σ (f S)) = 1 / 2 ∧
      endpointMean (n := 2 * k) (r := k) Endpoint.cube (1 / 2) f (cdfIndicator σ) = 1 / 4 ∧
      ∃ (i₀ : Fin (2 * k)) (c : ℝ), 0 < c ∧ f = cdfCounterFn (2 * k) k i₀ c := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_ge (1 / τ)
  set k := k₀ + 1 with hk
  have hk0 : 0 < k := Nat.succ_pos _
  have i₀ : Fin (2 * k) := ⟨0, by omega⟩
  set c : ℝ := Real.sqrt (min τ 1) with hc
  have hmin : 0 < min τ 1 := lt_min hτ one_pos
  have hcpos : 0 < c := Real.sqrt_pos.2 hmin
  have hc2 : c ^ 2 = min τ 1 := Real.sq_sqrt hmin.le
  refine ⟨k, cdfCounterFn (2 * k) k i₀ c, -c / 2, hk0, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    i₀, c, hcpos, rfl⟩
  · have : (k₀ : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      rw [hk]; push_cast; linarith [(Nat.cast_nonneg k₀ : (0 : ℝ) ≤ k₀)]
    linarith
  · show 1 ≤ min k (2 * k - k); omega
  · exact degreeProj_cdfCounterFn hk0 (by omega) i₀ c
  · rw [← hc2]; exact var_cdfCounterFn_le (by omega) i₀ c
  · intro i; rw [← hc2]; exact sliceInfluence_cdfCounterFn_le (by omega) i₀ c i
  · apply avg_cdfIndicator_cdfCounterFn hk0 (by omega) i₀ hcpos
    push_cast
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
    field_simp
  · exact cube_cdfIndicator_cdfCounterFn hk0 i₀ hcpos

/-- **Theorem 1.1 as printed (`Var f ≤ 1`) is false**, already for `p = 1/2`, `d = 1`,
`ε = 1/5`. -/
theorem not_cdfDistanceMainVarLeOne : ¬ CdfDistanceMainVarLeOne := by
  intro H
  obtain ⟨τ, hτ, Hτ⟩ := H (1 / 2) (by norm_num) (by norm_num) (1 / 5) (by norm_num) 1
  obtain ⟨k, f, σ, hk0, hn, hdeg, hproj, hvar, hinf, hslice, hcube, -⟩ :=
    cdf_distance_counterexample τ hτ
  have := Hτ (n := 2 * k) (r := k) (by omega) (by omega) f hdeg hproj
    (by push_cast; have : (k : ℝ) ≠ 0 := by exact_mod_cast hk0.ne'
        field_simp)
    hn (hvar.trans (min_le_right _ _)) (fun i => (hinf i).trans (min_le_left _ _)) σ
  rw [hslice, hcube] at this
  norm_num [abs_of_pos] at this

/-! ### The paper's strict CDF `Pr[f < σ]` -/

/-- Strict CDF indicator `1[x < σ]`; the paper states Theorem 1.1 with `Pr[f < σ]`. -/
def cdfIndicatorLt (σ : ℝ) : ℝ → ℝ := fun x => if x < σ then 1 else 0

lemma half_of_two_mul {k : ℕ} (hk : 0 < k) : ((k : ℕ) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by
  push_cast
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp

/-- On the slice, `Pr_ν[f_c < -c/2 + c/(4k)] = 1/2`. -/
lemma avg_cdfIndicatorLt_cdfCounterFn {k : ℕ} (hk : 0 < k) (i₀ : Fin (2 * k)) {c : ℝ}
    (hc : 0 < c) :
    avg (fun S : Slice (2 * k) k =>
      cdfIndicatorLt (-c / 2 + c / (4 * k)) (cdfCounterFn (2 * k) k i₀ c S)) = 1 / 2 := by
  have := nonempty_slice_of_le (n := 2 * k) (r := k) (by omega)
  have hrn2 := half_of_two_mul hk
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h4 : 0 < c / (4 * k) := by positivity
  have h4' : c / (4 * k) ≤ c / 4 :=
    div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith)
  have hpt : (fun S : Slice (2 * k) k =>
      cdfIndicatorLt (-c / 2 + c / (4 * k)) (cdfCounterFn (2 * k) k i₀ c S)) =
      fun S => 1 - coordIndicator i₀ S := by
    funext S
    simp only [cdfIndicatorLt, cdfCounterFn, coordIndicator, hrn2]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; linarith) | ring
  rw [hpt, avg_sub, avg_const]
  have := mean_coordIndicator (n := 2 * k) (m := k) hk (by omega) i₀
  unfold mean at this
  rw [this, hrn2]; norm_num

/-- On the cube `μ_{1/2}`, `Pr[F_c < -c/2 + c/(4k)] = 1/4`. -/
lemma cube_cdfIndicatorLt_cdfCounterFn {k : ℕ} (hk : 0 < k) (i₀ : Fin (2 * k)) {c : ℝ}
    (hc : 0 < c) :
    endpointMean (n := 2 * k) (r := k) Endpoint.cube (1 / 2) (cdfCounterFn (2 * k) k i₀ c)
        (cdfIndicatorLt (-c / 2 + c / (4 * k))) = 1 / 4 := by
  have hkpos : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpt : ∀ x : Fin (2 * k) → Bool,
      cdfIndicatorLt (-c / 2 + c / (4 * k))
          (harmonicExtensionBool (cdfCounterFn (2 * k) k i₀ c) x) = cubeEvent k i₀ x := by
    intro x
    rw [harmonicExtensionBool_cdfCounterFn hk (by omega) i₀ c x]
    obtain ⟨m, hm⟩ := sum_boolToReal_nat x
    have hn : ((2 * k : ℕ) : ℝ) = 2 * k := by push_cast; ring
    unfold cdfIndicatorLt cubeEvent
    rw [hm, hn]
    rcases hx : x i₀ with _ | _
    · have hb : boolToReal x i₀ = 0 := by simp [boolToReal, hx]
      rw [hb]
      have key : (c * (0 - (m : ℝ) / (2 * k)) < -c / 2 + c / (4 * k)) ↔ ((k : ℝ) ≤ m) := by
        have ht : 0 < c / (4 * k) := by positivity
        rw [show c * (0 - (m : ℝ) / (2 * k)) = c / (4 * k) * (-(2 * m)) by
              field_simp; ring,
          show -c / 2 + c / (4 * k) = c / (4 * k) * (1 - 2 * k) by field_simp; ring,
          mul_lt_mul_iff_of_pos_left ht]
        constructor
        · intro h
          have : k ≤ m := by
            by_contra hlt
            rw [not_le] at hlt
            have : (m : ℝ) + 1 ≤ k := by exact_mod_cast hlt
            linarith
          exact_mod_cast this
        · intro h; linarith
      simp only [key, true_and]
    · have hb : boolToReal x i₀ = 1 := by simp [boolToReal, hx]
      rw [hb]
      have hmle : (m : ℝ) ≤ 2 * k := by
        rw [← hm]
        calc ∑ j, boolToReal x j ≤ ∑ _j : Fin (2 * k), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ => by unfold boolToReal; split_ifs <;> norm_num
          _ = 2 * k := by simp
      have h4' : c / (4 * k) ≤ c / 4 :=
        div_le_div_of_nonneg_left hc.le (by norm_num) (by linarith)
      have : ¬ (c * (1 - (m : ℝ) / (2 * k)) < -c / 2 + c / (4 * k)) := by
        have : 0 ≤ 1 - (m : ℝ) / (2 * k) := by
          rw [sub_nonneg, div_le_one (by positivity)]; exact hmle
        intro h; nlinarith
      simp [this]
  unfold endpointMean
  rw [cubeMeanP_half]
  simp only [hpt, sum_cubeEvent]
  field_simp

/-- Theorem 1.1 with the printed inequalities: strict CDF `Pr[f < σ]`, strict `< ε`,
`Var f ≤ 1`, cube endpoint. This proposition is false (`not_cdfDistanceMainVarLeOne_strict`). -/
def CdfDistanceMainVarLeOneStrict : Prop :=
  ∀ (p : ℝ), 0 < p → p < 1 → ∀ ε : ℝ, 0 < ε → ∀ d : ℕ,
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        1 / τ ≤ (n : ℝ) →
        avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ σ : ℝ,
          |avg (fun S : Slice n r => cdfIndicatorLt σ (f S)) -
              endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicatorLt σ)| < ε

/-- **The printed form with strict CDF and strict `< ε` is false as well** (`p = 1/2`, `d = 1`,
`ε = 1/5`). -/
theorem not_cdfDistanceMainVarLeOne_strict : ¬ CdfDistanceMainVarLeOneStrict := by
  intro H
  obtain ⟨τ, hτ, Hτ⟩ := H (1 / 2) (by norm_num) (by norm_num) (1 / 5) (by norm_num) 1
  obtain ⟨k, f, σ, hk0, hn, hdeg, hproj, hvar, hinf, -, -, i₀, c, hc, rfl⟩ :=
    cdf_distance_counterexample τ hτ
  have := Hτ (n := 2 * k) (r := k) (by omega) (by omega) _ hdeg hproj
    (half_of_two_mul hk0).symm hn (hvar.trans (min_le_right _ _))
    (fun i => (hinf i).trans (min_le_left _ _)) (-c / 2 + c / (4 * k))
  rw [avg_cdfIndicatorLt_cdfCounterFn hk0 i₀ hc, cube_cdfIndicatorLt_cdfCounterFn hk0 i₀ hc] at this
  norm_num [abs_of_pos] at this

/-! ### Correct versions -/

lemma harmonicExtensionBool_mul {n r : ℕ} (hrn : r ≤ n) (a : ℝ) (f : Slice n r → ℝ)
    (x : Fin n → Bool) :
    harmonicExtensionBool (fun S => a * f S) x = a * harmonicExtensionBool f x := by
  unfold harmonicExtensionBool
  have : (fun S => a * f S) = a • f := rfl
  rw [this, harmonicExtension_smul hrn]
  rfl

lemma cdfIndicator_mul {a : ℝ} (ha : 0 < a) (σ y : ℝ) :
    cdfIndicator σ (a * y) = cdfIndicator (σ / a) y := by
  unfold cdfIndicator
  congr 1
  apply propext
  rw [le_div_iff₀ ha, mul_comm]

/-- A slice function of variance `0` is constant. -/
lemma eq_avg_of_var_eq_zero {n r : ℕ} (f : Slice n r → ℝ)
    (hV : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 = 0) (S : Slice n r) :
    f S = avg f := by
  classical
  have : Nonempty (Slice n r) := ⟨S⟩
  set m := avg f
  have hc : avg (fun S : Slice n r => (f S - m) ^ 2) = 0 := by
    have e : (fun S : Slice n r => (f S - m) ^ 2) =
        fun S => (f S ^ 2 + (-(2 * m)) * f S) + m ^ 2 := by funext S; ring
    rw [e, avg_add, avg_add, avg_mul_left, avg_const]
    have : avg (fun S : Slice n r => f S) = m := rfl
    rw [this]; linarith
  have := (avg_eq_zero_iff_of_nonneg (f := fun S : Slice n r => (f S - m) ^ 2)
    (fun S => sq_nonneg _)).1 hc
  have h := this S
  simp only [pow_eq_zero_iff (two_ne_zero), sub_eq_zero] at h
  exact h

/-- **Theorem 1.1, scale-invariant form.** For every `ε > 0` and `d` there is `τ > 0` (depending on
`p`, `ε`, `d`) such that for `n ≥ 1/τ`, `p = r/n`, and a slice function `f` of degree at most `d`
whose influences satisfy `Inf_i f ≤ τ · Var f`, the CDFs of `f` under `ν_{pn}` and under `μ_p`
differ by at most `ε` everywhere. At `Var f = 1` the hypothesis is the paper's; it covers every
variance (including `Var f = 0`), and `not_cdfDistanceMainVarLeOne` shows that the unnormalized
`Inf_i f ≤ τ` does not suffice. -/
theorem cor_cdf_distance_main_relInf
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (ε : ℝ) (hε : 0 < ε) (d : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        1 / τ ≤ (n : ℝ) →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤
          τ * (avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2)) →
        ∀ σ : ℝ,
          |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
              endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ)| ≤ ε := by
  obtain ⟨τ, hτ, H⟩ := cor_cdf_distance_main p hp_pos hp_lt_one ε hε d
  refine ⟨τ, hτ, ?_⟩
  intro n r hrn hn f hd hdeg hp hτn hinf σ
  set v := avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 with hv
  have := nonempty_slice_of_le hrn
  have hv_nonneg : 0 ≤ v := by
    have h1 : 0 ≤ avg (fun S : Slice n r => (f S - avg f) ^ 2) :=
      avg_nonneg fun S => sq_nonneg _
    have e : (fun S : Slice n r => (f S - avg f) ^ 2) =
        fun S => (f S ^ 2 + (-(2 * avg f)) * f S) + (avg f) ^ 2 := by funext S; ring
    rw [e, avg_add, avg_add, avg_mul_left, avg_const] at h1
    have : avg (fun S : Slice n r => f S) = avg f := rfl
    rw [this] at h1
    rw [hv]; linarith
  rcases hv_nonneg.lt_or_eq with hvpos | hv0
  · -- normalize: `g = f / √v`
    set a : ℝ := Real.sqrt v with ha
    have hapos : 0 < a := Real.sqrt_pos.2 hvpos
    have ha2 : a ^ 2 = v := Real.sq_sqrt hvpos.le
    set g : Slice n r → ℝ := fun S => a⁻¹ * f S with hg
    have hgdeg : ∀ s : ℕ, d < s → degreeProj s g = 0 := by
      intro s hs
      rw [hg, SpectralUtils.degreeProj_smul, hdeg s hs]
      funext S; simp
    have hgvar : avg (fun S : Slice n r => g S ^ 2) - (avg g) ^ 2 = 1 := by
      have e1 : (fun S : Slice n r => g S ^ 2) = fun S => (a⁻¹) ^ 2 * f S ^ 2 := by
        funext S; rw [hg]; ring
      rw [e1, avg_mul_left, hg, avg_mul_left]
      have : avg (fun S : Slice n r => f S) = avg f := rfl
      rw [this, mul_pow, ← mul_sub, ← hv, inv_pow, ha2]
      exact inv_mul_cancel₀ hvpos.ne'
    have hginf : ∀ i : Fin n, sliceInfluence (n := n) (r := r) g i ≤ τ := by
      intro i
      rw [hg, Applications.sliceInfluence_smul, inv_pow, ha2]
      rw [inv_mul_le_iff₀ hvpos, mul_comm]
      exact hinf i
    have := H hrn hn g hd hgdeg hp hτn hgvar hginf (σ / a)
    have hslice : (fun S : Slice n r => cdfIndicator σ (f S)) =
        fun S => cdfIndicator (σ / a) (g S) := by
      funext S
      rw [hg, ← cdfIndicator_mul hapos]
      congr 1
      field_simp
    have hcube : endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ) =
        endpointMean (n := n) (r := r) Endpoint.cube p g (cdfIndicator (σ / a)) := by
      simp only [endpointMean]
      congr 1
      funext x
      rw [hg, harmonicExtensionBool_mul hrn, ← cdfIndicator_mul hapos]
      congr 1
      field_simp
    rw [hslice, hcube]
    exact this
  · -- `Var f = 0`: `f` is constant, and so is its harmonic extension
    obtain ⟨m, rfl⟩ : ∃ m : ℝ, f = fun _ => m :=
      ⟨avg f, funext (eq_avg_of_var_eq_zero f hv0.symm)⟩
    unfold endpointMean harmonicExtensionBool
    rw [harmonicExtension_const hrn, avg_const, cubeMeanP_const, sub_self, abs_zero]
    exact hε.le

/-- **Theorem 1.1 with `Var f ≤ 1` and a variance floor.** For every `ε > 0`, `d` and `v₀ > 0`
there is `τ = τ(p, ε, d, v₀) > 0` such that the printed conclusion holds for every `f` of degree at
most `d` with `v₀ ≤ Var f ≤ 1` and influences at most `τ`, when `n ≥ 1/τ`. The floor is necessary
(`not_cdfDistanceMainVarLeOne`). The upper bound `Var f ≤ 1` is kept from the paper; the proof
does not use it. -/
theorem cor_cdf_distance_main_varLeOne
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (ε : ℝ) (hε : 0 < ε) (d : ℕ)
    (v₀ : ℝ) (hv₀ : 0 < v₀) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        1 / τ ≤ (n : ℝ) →
        v₀ ≤ avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 →
        avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1 →
        (∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) →
        ∀ σ : ℝ,
          |avg (fun S : Slice n r => cdfIndicator σ (f S)) -
              endpointMean (n := n) (r := r) Endpoint.cube p f (cdfIndicator σ)| ≤ ε := by
  obtain ⟨τ, hτ, H⟩ := cor_cdf_distance_main_relInf p hp_pos hp_lt_one ε hε d
  refine ⟨min τ (τ * v₀), lt_min hτ (mul_pos hτ hv₀), ?_⟩
  intro n r hrn hn f hd hdeg hp hτn hvlo _ hinf σ
  have hτn' : 1 / τ ≤ (n : ℝ) :=
    le_trans (one_div_le_one_div_of_le (lt_min hτ (mul_pos hτ hv₀)) (min_le_left _ _)) hτn
  refine H hrn hn f hd hdeg hp hτn' ?_ σ
  intro i
  calc sliceInfluence (n := n) (r := r) f i ≤ min τ (τ * v₀) := hinf i
    _ ≤ τ * v₀ := min_le_right _ _
    _ ≤ τ * (avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2) :=
        mul_le_mul_of_nonneg_left hvlo hτ.le

end

end

end

end Invariance.FKMW
