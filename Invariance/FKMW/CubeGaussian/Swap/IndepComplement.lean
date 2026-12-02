import Invariance.FKMW.CubeGaussian.Swap.Basic
open Finset

/-!
# Independence of a hybrid coordinate from the other coordinates

On the common cube/Gaussian product space `Ω n`, the coordinates of the hybrid
`replaceOn (X n p0) (Y n) s` are independent. This file proves that coordinate `k` is independent
of the tuple of all other coordinates (`indep_replaceOn_coord_complTuple`), hence of any
measurable function of that tuple (`indep_replaceOn_coord_of_measurable_complTuple`). This covers
the independence statements needed for several polynomials at once, as in the Lindeberg bound
for product test functions.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian

variable {n : ℕ}

/-- For `0 ≤ p0 ≤ 1`, coordinate `k` of the hybrid `replaceOn (X n p0) (Y n) s` is independent of
the tuple of its coordinates `i ≠ k`. -/
lemma indep_replaceOn_coord_complTuple
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (s : Finset (Fin n)) (k : Fin n) :
    IndepFun
      (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
      (fun ω : Ω n =>
        fun i : (Finset.univ.erase k : Finset (Fin n)) =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
      (μΩ (n := n) p0) := by
  classical
  -- Coordinatewise independence of the `replaceOn` family.
  have hind :=
    iIndepFun_replaceOn (n := n) (p0 := p0) hp0 hp1 (s := s)
  -- Independence between the singleton `{k}`-tuple and the complement tuple.
  have hind_tuples :
      IndepFun
        (fun ω : Ω n =>
          fun i : ({k} : Finset (Fin n)) =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (fun ω : Ω n =>
          fun i : (Finset.univ.erase k : Finset (Fin n)) =>
            LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (μΩ (n := n) p0) := by
    have hdisj : Disjoint ({k} : Finset (Fin n)) (Finset.univ.erase k) := by simp
    have hmeas_coord : ∀ i : Fin n, Measurable (fun ω : Ω n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
      intro i
      by_cases hi : i ∈ s
      · simpa [Function.comp_def, LindebergTelescope.replaceOn, hi, Y] using
          (measurable_snd.comp (measurable_pi_apply i))
      · have hstd : Measurable (stdBool p0) := by
          classical
          exact measurable_of_finite (stdBool p0)
        have hfst : Measurable fun ω : Ω n => (ω i).1 := measurable_fst.comp (measurable_pi_apply i)
        simpa [Function.comp_def, LindebergTelescope.replaceOn, hi, X, Y] using (hstd.comp hfst)
    have :=
      (ProbabilityTheory.iIndepFun.indepFun_finset
        (S := ({k} : Finset (Fin n))) (T := (Finset.univ.erase k : Finset (Fin n)))
        hdisj hind hmeas_coord)
    simpa using this
  -- Project the singleton tuple to the coordinate `k`.
  let i0 : ({k} : Finset (Fin n)) := ⟨k, Finset.mem_singleton_self k⟩
  let proj : (({k} : Finset (Fin n)) → ℝ) → ℝ := fun t => t i0
  have hproj : Measurable proj := by
    simpa [proj] using (measurable_pi_apply i0)
  have h := (ProbabilityTheory.IndepFun.comp hind_tuples hproj measurable_id)
  -- `proj` of the singleton tuple is exactly the coordinate `k`.
  simpa [Function.comp_def, proj, i0] using h

/-- For `0 ≤ p0 ≤ 1`, coordinate `k` of the hybrid `replaceOn (X n p0) (Y n) s` is independent of
`H` applied to the tuple of its coordinates `i ≠ k`, for every measurable `H`. -/
lemma indep_replaceOn_coord_of_measurable_complTuple
    (p0 : ℝ) (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (s : Finset (Fin n)) (k : Fin n)
    {β : Type*} [MeasurableSpace β] {H : ((Finset.univ.erase k) → ℝ) → β}
    (hH : Measurable H) :
    IndepFun
      (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
      (fun ω : Ω n =>
        H (fun i : (Finset.univ.erase k) =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
      (μΩ (n := n) p0) := by
  -- Compose `indep_replaceOn_coord_complTuple` with the measurable map `H` on the complement tuple.
  have hind :=
    indep_replaceOn_coord_complTuple (n := n) (p0 := p0) hp0 hp1 (s := s) (k := k)
  exact ProbabilityTheory.IndepFun.comp hind measurable_id hH

end CubeGaussian

end

end Invariance.FKMW
