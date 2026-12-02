import Invariance.FKMW.CubeGaussian.Lindeberg.Telescope
open Finset

/-!
# The Lindeberg telescope with set-dependent bounds

In the Lindeberg method the bound for inserting coordinate `k` into the set `s` of already
replaced coordinates usually depends on `s`, while
`abs_integral_replaceOn_univ_sub_replaceOn_empty_le_sum` takes a bound depending on `k` alone.
This file defines `stepSup step k`, which dominates `step s k` for every `s ∌ k`, and proves the
telescope with the bound `∑ k, stepSup step k`.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory

noncomputable section

namespace LindebergTelescope

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
variable {n : ℕ}

/-- The maximum over all `s ⊆ univ` of `step s k` if `k ∉ s` and of `0` if `k ∈ s` (the telescope
never inserts `k` into a set already containing it). -/
noncomputable def stepSup (step : Finset (Fin n) → Fin n → ℝ) (k : Fin n) : ℝ :=
  (Finset.univ.powerset).sup' (by simp) (fun s => if k ∈ s then 0 else step s k)

/-- `Finset.sup'` does not depend on the proof of nonemptiness. -/
lemma sup'_eq_sup' {α β : Type*} [SemilatticeSup α] {s : Finset β} (H₁ H₂ : s.Nonempty) (f : β → α) :
    s.sup' H₁ f = s.sup' H₂ f := by
  -- `sup'_le_iff` characterizes the supremum as the least upper bound.
  apply le_antisymm
  · refine (Finset.sup'_le_iff (s := s) (H := H₁) (f := f) (a := s.sup' H₂ f)).2 ?_
    exact (Finset.sup'_le_iff (s := s) (H := H₂) (f := f) (a := s.sup' H₂ f)).1 le_rfl
  · refine (Finset.sup'_le_iff (s := s) (H := H₂) (f := f) (a := s.sup' H₁ f)).2 ?_
    exact (Finset.sup'_le_iff (s := s) (H := H₁) (f := f) (a := s.sup' H₁ f)).1 le_rfl

lemma le_stepSup_of_notMem (step : Finset (Fin n) → Fin n → ℝ) {s : Finset (Fin n)} {k : Fin n}
    (hk : k ∉ s) :
    step s k ≤ stepSup (n := n) step k := by
  classical
  let t : Finset (Finset (Fin n)) := Finset.univ.powerset
  let f : Finset (Fin n) → ℝ := fun u => if k ∈ u then 0 else step u k
  have hs : s ∈ t := by
    -- Every finset is a subset of `univ`.
    exact Finset.mem_powerset.2 (by simp)
  have ht_ne : t.Nonempty := by simp [t]
  have hle_witness : f s ≤ t.sup' ⟨s, hs⟩ f := by
    exact Finset.le_sup' (s := t) (f := f) hs
  have hsup_eq : t.sup' ⟨s, hs⟩ f = t.sup' ht_ne f := sup'_eq_sup' (s := t) ⟨s, hs⟩ ht_ne f
  have hle : f s ≤ t.sup' ht_ne f := by simpa [hsup_eq] using hle_witness
  simpa [stepSup, t, f, hk] using hle

omit [IsProbabilityMeasure μ] in
/-- The Lindeberg telescope with set-dependent bounds: if inserting `k ∉ s` changes the
expectation of `F` by at most `step s k`, then
`|E[F(replaceOn x y univ)] - E[F(replaceOn x y ∅)]| ≤ ∑ k, stepSup step k`. -/
theorem abs_integral_replaceOn_univ_sub_replaceOn_empty_le_sum_stepSup
    (x y : Fin n → Ω → ℝ) (F : (Fin n → ℝ) → Ω → ℝ)
    (step : Finset (Fin n) → Fin n → ℝ)
    (hstep :
      ∀ (s : Finset (Fin n)) (k : Fin n), k ∉ s →
        |∫ ω, F (replaceOn (n := n) x y (insert k s) · ω) ω ∂μ
            - ∫ ω, F (replaceOn (n := n) x y s · ω) ω ∂μ|
          ≤ step s k) :
    |∫ ω, F (replaceOn (n := n) x y (Finset.univ) · ω) ω ∂μ
        - ∫ ω, F (replaceOn (n := n) x y ∅ · ω) ω ∂μ|
      ≤ ∑ k : Fin n, stepSup (n := n) step k := by
  classical
  -- Apply the basic telescope lemma with the coordinate-only bound `stepSup step`.
  refine
    (abs_integral_replaceOn_univ_sub_replaceOn_empty_le_sum (μ := μ) (n := n)
      (x := x) (y := y) (F := F) (step := fun k => stepSup (n := n) step k) ?_)
  intro s k hk
  have h1 := hstep s k hk
  have h2 : step s k ≤ stepSup (n := n) step k := le_stepSup_of_notMem (n := n) step hk
  exact le_trans h1 h2

end LindebergTelescope

end
