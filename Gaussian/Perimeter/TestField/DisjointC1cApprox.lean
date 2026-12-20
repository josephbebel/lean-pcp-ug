import Gaussian.Perimeter.TestField.C1cDenseInC0
import ForMathlib.Topology.MetricSpace.DisjointThickenings

/-!
# Disjoint-support approximation `C_c → C¹_c`

A finite family of compactly supported continuous functions with pairwise-disjoint `tsupport`
is approximated in `C₀` norm by a family of `C¹_c` functions whose `tsupport`s are still pairwise
disjoint. The proof combines the support-controlled approximation lemma
`exists_c1c_norm_sub_lt_of_cc_tsupport_subset_cthickening` with disjoint thickenings of the
supports.

When simple vector fields are approximated by test fields, disjoint supports keep the pointwise
constraint `l2Norm ≤ 1` without a nonsmooth projection onto the unit ball.
-/

namespace Gaussian

open scoped BigOperators
open scoped ZeroAtInfty CompactlySupported

open Topology _root_.Metric

noncomputable section

namespace C1cScalar

variable {n : ℕ} {ι : Type*}

/-- Local name for `ℝⁿ = Fin n → ℝ`. -/
abbrev E := Fin n → ℝ

local instance instSubC0DisjointC1cApprox : Sub (C₀(E (n := n), ℝ)) := ZeroAtInftyContinuousMap.instSub
local instance instAddGroupC0DisjointC1cApprox : AddGroup (C₀(E (n := n), ℝ)) :=
  ZeroAtInftyContinuousMap.instAddGroup
local instance instNormedAddCommGroupC0DisjointC1cApprox :
    NormedAddCommGroup (C₀(E (n := n), ℝ)) := ZeroAtInftyContinuousMap.instNormedAddCommGroup

/-- Given finitely many `φ i ∈ C_c(ℝⁿ)`, `i ∈ t`, with pairwise-disjoint topological supports and
`ε > 0`, there are `ψ i ∈ C¹_c` with `‖φ i - ψ i‖ < ε` in `C₀` and pairwise-disjoint topological
supports. -/
theorem exists_c1c_of_cc_pairwiseDisjoint_tsupport
    (t : Finset ι) (φ : ι → C_c(E (n := n), ℝ))
    (hdisj : (t : Set ι).Pairwise (fun i j =>
      Disjoint (tsupport (φ i : E (n := n) → ℝ)) (tsupport (φ j : E (n := n) → ℝ))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ι → C1cScalar n,
      (∀ i ∈ t,
        ‖(ZeroAtInftyContinuousMap.ofClass (φ i)) -
          (show C₀(E (n := n), ℝ) from C1cScalar.toC0 (n := n) (ψ i))‖ < ε) ∧
        (t : Set ι).Pairwise (fun i j =>
          Disjoint (tsupport (ψ i : E (n := n) → ℝ)) (tsupport (ψ j : E (n := n) → ℝ))) := by
  classical
  -- First, thicken the disjoint compact supports to obtain disjoint neighborhoods.
  let K : ι → Set (E (n := n)) := fun i => tsupport (φ i : E (n := n) → ℝ)
  have hKc : ∀ i ∈ t, IsCompact (K i) := by
    intro i hi
    -- `C_c` carries `HasCompactSupport`, which is compactness of `tsupport`.
    simpa [K, HasCompactSupport] using (φ i).hasCompactSupport'
  have hKdisj : (t : Set ι).Pairwise (fun i j => Disjoint (K i) (K j)) := by
    intro i hi j hj hij
    simpa [K] using (hdisj hi hj hij)
  rcases ForMathlib.Metric.exists_thickening_pairwiseDisjoint_of_isCompact (t := t) (K := K)
      (hKc := hKc) (hdisj := hKdisj) with ⟨δ, hδpos, hδdisj⟩
  -- We will work with `cthickening (δ/2)`, which is contained in `thickening δ`.
  set δc : ℝ := δ / 2 with hδc
  have hδcpos : 0 < δc := by
    have : 0 < δ / 2 := by linarith [hδpos]
    simpa [δc, hδc] using this
  have hcth_sub_th :
      ∀ i, _root_.Metric.cthickening δc (K i) ⊆ _root_.Metric.thickening δ (K i) := by
    intro i
    have hlt : δc < δ := by
      -- `δ/2 < δ` for `0 < δ`.
      have : (δ / 2 : ℝ) < δ := by nlinarith [hδpos]
      simpa [δc, hδc] using this
    exact _root_.Metric.cthickening_subset_thickening' (δ₂_pos := hδpos) (hlt := hlt) (K i)
  have hcthdisj :
      (t : Set ι).Pairwise (fun i j =>
        Disjoint (_root_.Metric.cthickening δc (K i)) (_root_.Metric.cthickening δc (K j))) := by
    intro i hi j hj hij
    exact (hδdisj hi hj hij).mono (hcth_sub_th i) (hcth_sub_th j)
  -- Approximate each `φ i` by a `C¹_c` function supported in `cthickening δ (tsupport φ i)`.
  choose ψ0 hψε0 hψsupp0 using fun i hi =>
    exists_c1c_norm_sub_lt_of_cc_tsupport_subset_cthickening (n := n) (f := φ i)
      (ε := ε) (δ := δc) hε hδcpos
  -- Totalize the dependent choice.
  let ψ : ι → C1cScalar n := fun i => if hi : i ∈ t then ψ0 i hi else 0
  refine ⟨ψ, ?_, ?_⟩
  · intro i hi
    simpa [ψ, hi] using hψε0 i hi
  · intro i hi j hj hij
    refine (hcthdisj hi hj hij).mono ?_ ?_
    · -- unfold the totalized choice `ψ` at `i ∈ t`
      have hit : i ∈ t := by simpa using hi
      have hψeq : ψ i = ψ0 i hit := by simp [ψ, hit]
      simpa [hψeq, K] using hψsupp0 i hi
    · have hjt : j ∈ t := by simpa using hj
      have hψeq : ψ j = ψ0 j hjt := by simp [ψ, hjt]
      simpa [hψeq, K] using hψsupp0 j hj

end C1cScalar

end

end Gaussian
