import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UrysohnsLemma

/-!
# Density of `C_c(X,ℝ)` in `C₀(X,ℝ)`

On a locally compact Hausdorff space, compactly supported continuous functions (`C_c`) are dense
in the continuous functions vanishing at infinity (`C₀`) for the sup norm (`cc_denseRange_toC0`).
This is used to extend measure representations proved on `C_c` to `C₀`. The approximant of `f`
is `f * φ` for a Urysohn cutoff `φ` that equals `1` on a compact set outside which `|f|` is small.
-/

open scoped ZeroAtInfty CompactlySupported

namespace ForMathlib

noncomputable section

namespace SignedRMK

open Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

local instance instSubC0CcDense : Sub (C₀(X, ℝ)) := ZeroAtInftyContinuousMap.instSub
local instance instAddGroupC0CcDense : AddGroup (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instAddGroup
local instance instNormedAddCommGroupC0CcDense : NormedAddCommGroup (C₀(X, ℝ)) :=
  ZeroAtInftyContinuousMap.instNormedAddCommGroup

omit [T2Space X] [LocallyCompactSpace X] in
lemma exists_isCompact_abs_lt_of_zeroAtInfty (f : C₀(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, |f x| < ε := by
  classical
  have hzero : Filter.Tendsto f (Filter.cocompact X) (𝓝 (0 : ℝ)) := by
    simpa using f.zero_at_infty'
  have hball : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds _ hε
  have hs_mem : f ⁻¹' Metric.ball (0 : ℝ) ε ∈ Filter.cocompact X :=
    hzero.eventually hball
  rcases Filter.mem_cocompact.mp hs_mem with ⟨K, hKc, hKsub⟩
  refine ⟨K, hKc, ?_⟩
  intro x hxK
  have hxBall : f x ∈ Metric.ball (0 : ℝ) ε := hKsub hxK
  simpa [Metric.mem_ball, Real.dist_eq, abs_sub_comm, sub_eq_add_neg, add_comm] using hxBall

omit [T2Space X] [LocallyCompactSpace X] in
lemma hasCompactSupport_mul_left {f g : C(X, ℝ)} (hg : HasCompactSupport g) :
    HasCompactSupport (f * g) :=
  hg.mul_left

/-- Urysohn cutoff: a compact set `K` has a compactly supported continuous `φ` with values in
`[0,1]` and `φ = 1` on `K`. -/
lemma exists_bump_one_of_isCompact (K : Set X) (hK : IsCompact K) :
    ∃ φ : C_c(X, ℝ),
      (∀ x ∈ K, (ContinuousMap.ofClass φ) x = 1) ∧
      (∀ x, (ContinuousMap.ofClass φ) x ∈ Set.Icc (0 : ℝ) 1) := by
  classical
  rcases exists_isOpen_superset_and_isCompact_closure (K := K) hK with ⟨V, hVopen, hKV, -⟩
  rcases exists_continuousMap_one_of_isCompact_subset_isOpen (X := X) hK hVopen hKV with
    ⟨φ0, hφK, hφ_compact, -, hφIcc⟩
  refine ⟨⟨φ0, hasCompactSupport_def.mpr hφ_compact⟩, ?_, ?_⟩
  · intro x hx
    simpa using hφK hx
  · intro x
    simpa using hφIcc x



lemma abs_one_sub_le_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |1 - t| ≤ 1 := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 := ht.2
  have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have h1 : 1 - t ≤ 1 := by linarith
  simpa [abs_of_nonneg h0] using h1

lemma abs_sub_mul_le_abs_of_mem_Icc {a t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |a - a * t| ≤ |a| := by
  -- `a - a*t = a*(1-t)` and `|1-t| ≤ 1`
  have habs : |1 - t| ≤ 1 := abs_one_sub_le_one_of_mem_Icc (t := t) ht
  calc
    |a - a * t| = |a * (1 - t)| := by
      have : a - a * t = a * (1 - t) := by ring
      simp [this]
    _ = |a| * |1 - t| := by simp [abs_mul]
    _ ≤ |a| * 1 := mul_le_mul_of_nonneg_left habs (abs_nonneg a)
    _ = |a| := by simp

/-- Every `f ∈ C₀(X,ℝ)` is within `ε` of a compactly supported continuous function. -/
lemma exists_cc_norm_sub_lt (f : C₀(X, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(X, ℝ), ‖(f - (ZeroAtInftyContinuousMap.ofClass g))‖ < ε := by
  classical
  have hε2 : 0 < ε / 2 := half_pos hε
  rcases exists_isCompact_abs_lt_of_zeroAtInfty (X := X) f hε2 with ⟨K, hKc, hKsmall⟩
  rcases exists_bump_one_of_isCompact (X := X) K hKc with ⟨φ, hφK, hφIcc⟩
  -- define `g := f * φ` (compact support via `φ`)
  let g0 : C(X, ℝ) :=
    ⟨fun x => f x * (ContinuousMap.ofClass φ) x, (f.continuous_toFun.mul (φ.1.continuous))⟩
  have hg0 : HasCompactSupport g0 := by
    -- compact support is inherited from `φ`
    exact hasCompactSupport_mul_left (f := f.toContinuousMap) (g := (ContinuousMap.ofClass φ)) φ.2
  let g : C_c(X, ℝ) := ⟨g0, hg0⟩
  refine ⟨g, ?_⟩
  -- pointwise bound: on `K` the cutoff is exact, outside `K` the value of `f` is small.
  have hpoint : ∀ x, ‖(f - (ZeroAtInftyContinuousMap.ofClass g)) x‖ ≤ ε / 2 := by
    intro x
    by_cases hxK : x ∈ K
    · -- on `K`, `φ = 1`, hence `g x = f x` and the difference is zero
      have hφx : (ContinuousMap.ofClass φ) x = 1 := by simpa using hφK x hxK
      have hφx' : φ x = 1 := by simpa using hφx
      have hx : (ZeroAtInftyContinuousMap.ofClass g) x = f x := by
        simp [g, g0, hφx']
      have hx' : g x = f x := by
        simpa using hx
      have : f x - g x = 0 := by
        simp [hx']
      simp [this, hε2.le]
    · have hf_small : |f x| < ε / 2 := hKsmall x hxK
      have hmul : |f x - (f x * (ContinuousMap.ofClass φ) x)| ≤ |f x| :=
        abs_sub_mul_le_abs_of_mem_Icc (a := f x) (t := (ContinuousMap.ofClass φ) x) (hφIcc x)
      have : ‖(f - (ZeroAtInftyContinuousMap.ofClass g)) x‖ ≤ ε / 2 := by
        have : |(f - (ZeroAtInftyContinuousMap.ofClass g)) x| ≤ ε / 2 := by
          -- rewrite the difference pointwise as `f - f*φ`
          have : (f - (ZeroAtInftyContinuousMap.ofClass g)) x = f x - f x * (ContinuousMap.ofClass φ) x := by
            simp [g, g0]
          -- use `|f - f*φ| ≤ |f|` and `|f| < ε/2`
          rw [this]
          exact le_trans hmul (le_of_lt hf_small)
        simpa [Real.norm_eq_abs] using this
      exact this
  -- bound the norm using the induced `toBCF` norm.
  have hn : ‖(f - (ZeroAtInftyContinuousMap.ofClass g)).toBCF‖ ≤ ε / 2 := by
    have h0 : (0 : ℝ) ≤ ε / 2 := le_of_lt hε2
    refine (BoundedContinuousFunction.norm_le (f := (f - (ZeroAtInftyContinuousMap.ofClass g)).toBCF) h0).2 ?_
    intro x
    simpa using hpoint x
  have hn' : ‖f - (ZeroAtInftyContinuousMap.ofClass g)‖ ≤ ε / 2 := by
    simpa using hn
  exact lt_of_le_of_lt hn' (half_lt_self hε)

/-- Compactly supported continuous functions are dense in `C₀(X,ℝ)` when `X` is locally compact
and Hausdorff. -/
theorem cc_denseRange_toC0 :
    DenseRange (fun g : C_c(X, ℝ) => (ZeroAtInftyContinuousMap.ofClass g)) := by
  classical
  refine Metric.denseRange_iff.2 ?_
  intro f ε hε
  rcases exists_cc_norm_sub_lt (X := X) f hε with ⟨g, hg⟩
  refine ⟨g, ?_⟩
  simpa [Metric.mem_ball, dist_eq_norm] using hg

end SignedRMK

end

end ForMathlib
