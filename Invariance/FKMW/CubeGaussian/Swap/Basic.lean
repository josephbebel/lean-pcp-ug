import Invariance.FKMW.CubeGaussian.Telescoped
import Mathlib.Probability.Independence.Basic
open Finset

/-!
# Single-coordinate swap: independence facts

Independence facts for one step of the cube-to-Gaussian Lindeberg replacement, used to apply
`Lindeberg.singleSwap_bound_poly` on the common product probability space of
`Invariance.FKMW.CubeGaussian.Telescoped`.

The swapped coordinate (cube or Gaussian) is independent of the pair
`(polySplitA, polySplitB)`, since that pair depends only on the other coordinates.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

namespace CubeGaussian
open Boolean

variable {n : ℕ}

/-- Short name for the product measure `μ n p` on the common space `Ω n`. -/
abbrev μΩ (n : ℕ) (p : ℝ) : Measure (Ω n) := μ (n := n) p

section Independence

variable (p0 : ℝ)

/-- The coordinate family `ω ↦ ω i` is independent under the product measure. -/
lemma iIndepFun_coord (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) :
    ProbabilityTheory.iIndepFun (fun i (ω : Ω n) => ω i) (μΩ (n := n) p0) := by
  classical
  have : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) hp0 hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  -- `iIndepFun_pi` with `X i = id` on each coordinate.
  have hmeas : ∀ i : Fin n, AEMeasurable (fun c : Coord => c) (μCoord p0) := by
    intro i
    exact aemeasurable_id
  simpa [μΩ, μ, Coord] using
    (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => μCoord p0) (X := fun _ : Fin n => fun c : Coord => c) hmeas)

/-- The real coordinates `replaceOn X Y s i` (Gaussian for `i ∈ s`, standardized cube
otherwise) are independent, since each depends only on `ω i`. -/
lemma iIndepFun_replaceOn (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1) (s : Finset (Fin n)) :
    ProbabilityTheory.iIndepFun
      (fun i (ω : Ω n) => (LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω))
      (μΩ (n := n) p0) := by
  classical
  have : IsProbabilityMeasure (μCoord p0) :=
    μCoord_isProbabilityMeasure (p := p0) hp0 hp1
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    infer_instance
  -- Each `replaceOn` coordinate depends only on `ω i`, so `iIndepFun_pi` applies directly.
  have hmeas :
      ∀ i : Fin n,
        AEMeasurable (fun c : Coord =>
          if i ∈ s then c.2 else stdBool p0 c.1) (μCoord p0) := by
    intro i
    -- `Coord` is a product of discrete `Bool` and Borel `ℝ`, so these maps are measurable.
    refine Measurable.aemeasurable ?_
    by_cases hi : i ∈ s
    · -- If `i ∈ s`, this is the second component.
      simpa [hi] using (measurable_snd : Measurable fun c : Coord => c.2)
    · -- `stdBool p0` is a function on `Bool`, hence measurable (finite domain).
      have hstd : Measurable (stdBool p0) := by
        classical
        exact measurable_of_finite (stdBool p0)
      simpa [Function.comp_def, hi] using (hstd.comp measurable_fst)
  -- The family is `fun i ω => g i (ω i)` with coordinate maps `g i`.
  have : ∀ i : Fin n, IsProbabilityMeasure ((fun _ : Fin n => μCoord p0) i) := fun _ => by
    dsimp
    exact μCoord_isProbabilityMeasure (p := p0) hp0 hp1
  have hind :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => μCoord p0)
      (X := fun i : Fin n => fun c : Coord => if i ∈ s then c.2 else stdBool p0 c.1) hmeas
  simpa [μΩ, μ, LindebergTelescope.replaceOn, X, Y, Coord] using hind

/-- The swapped coordinate is independent of the pair `(polySplitA, polySplitB)` evaluated at
the stage-`s` coordinates, for any stage `s` with `k ∉ s`. -/
lemma indep_replaceOn_coord_polySplits (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (p : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n))
    (hk : k ∉ s) :
    IndepFun
      (fun ω : Ω n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
      (fun ω : Ω n =>
        (Lindeberg.polySplitA p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
         Lindeberg.polySplitB p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
      (μΩ (n := n) p0) := by
  classical
  -- Use `iIndepFun_replaceOn` and then the standard "singleton vs complement" independence lemma.
  have hind :=
    iIndepFun_replaceOn (n := n) (p0 := p0) hp0 hp1 (s := s)
  -- Independence between the singleton `{k}`-tuple and the `(univ.erase k)`-tuple.
  have hind_tuples :
      IndepFun
        (fun ω : Ω n => fun i : ({k} : Finset (Fin n)) => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (fun ω : Ω n => fun i : (Finset.univ.erase k : Finset (Fin n)) =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (μΩ (n := n) p0) := by
    have hdisj : Disjoint ({k} : Finset (Fin n)) (Finset.univ.erase k) := by
      simp
    have hmeas_coord : ∀ i : Fin n, Measurable (fun ω : Ω n =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
      intro i
      by_cases hi : i ∈ s
      · -- If `i ∈ s`, this is `ω ↦ (ω i).2`.
        simpa [Function.comp_def, LindebergTelescope.replaceOn, hi, Y] using (measurable_snd.comp (measurable_pi_apply i))
      · -- If `i ∉ s`, this is `ω ↦ stdBool p0 (ω i).1`.
        have hstd : Measurable (stdBool p0) := by
          classical
          exact measurable_of_finite (stdBool p0)
        have hfst : Measurable fun ω : Ω n => (ω i).1 := measurable_fst.comp (measurable_pi_apply i)
        simpa [Function.comp_def, LindebergTelescope.replaceOn, hi, X, Y] using (hstd.comp hfst)
    have := (ProbabilityTheory.iIndepFun.indepFun_finset
      (S := ({k} : Finset (Fin n))) (T := (Finset.univ.erase k : Finset (Fin n)))
      hdisj hind hmeas_coord)
    simpa using this
  -- Compose the tuple independence with measurable maps:
  --   - project the singleton tuple to its unique coordinate,
  --   - map the complement tuple to `(polySplitA, polySplitB)` by extending with `0` on `k`.
  let T : Finset (Fin n) := Finset.univ.erase k
  let i0 : ({k} : Finset (Fin n)) := ⟨k, Finset.mem_singleton_self k⟩
  let proj : (({k} : Finset (Fin n)) → ℝ) → ℝ := fun t => t i0
  have hproj : Measurable proj := by
    simpa [proj] using (measurable_pi_apply i0)
  let extend0 : (T → ℝ) → (Fin n → ℝ) :=
    fun t i => if hi : i = k then 0 else t ⟨i, by
      have : i ∈ T := by
        simp [T, Finset.mem_erase, hi]
      exact this⟩
  let H : (T → ℝ) → ℝ × ℝ :=
    fun t => (Lindeberg.polySplitA p k (extend0 t), Lindeberg.polySplitB p k (extend0 t))
  have hH : Measurable H := by
    classical
    have hcoord : ∀ i : Fin n, Measurable fun t : T → ℝ => extend0 t i := by
      intro i
      by_cases hi : i = k
      · subst hi
        simp [extend0]
      · -- Off `k`, it is just a coordinate projection.
        let iT : T := ⟨i, by
          have : i ∈ T := by simp [T, Finset.mem_erase, hi]
          exact this⟩
        have : Measurable (fun t : T → ℝ => t iT) := by
          simpa using (measurable_pi_apply iT)
        simpa [extend0, hi] using this
    have hext : Measurable extend0 := by
      refine Measurable.of_eval (fun i => hcoord i)
    have hA : Measurable (fun t : T → ℝ => Lindeberg.polySplitA p k (extend0 t)) := by
      classical
      unfold Lindeberg.polySplitA
      simpa using
        (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
          (f := fun S : Finset (Fin n) =>
            fun t : T → ℝ =>
              (if k ∈ S then 0 else p.coeff S) * ∏ i ∈ S, (extend0 t) i)
          (by
            intro S hS
            have hprod :
                Measurable (fun t : T → ℝ => ∏ i ∈ S, (extend0 t) i) := by
              refine Finset.measurable_prod S (fun i hiS => hcoord i)
            have hconst : Measurable (fun _ : T → ℝ => (if k ∈ S then 0 else p.coeff S)) := measurable_const
            simpa [Pi.mul_def, ite_mul, zero_mul, mul_assoc] using hconst.mul hprod))
    have hB : Measurable (fun t : T → ℝ => Lindeberg.polySplitB p k (extend0 t)) := by
      classical
      unfold Lindeberg.polySplitB
      simpa using
        (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
          (f := fun S : Finset (Fin n) =>
            fun t : T → ℝ =>
              (if k ∈ S then p.coeff S else 0) * ∏ i ∈ S.erase k, (extend0 t) i)
          (by
            intro S hS
            have hprod :
                Measurable (fun t : T → ℝ => ∏ i ∈ S.erase k, (extend0 t) i) := by
              refine Finset.measurable_prod (S.erase k) (fun i hiS => hcoord i)
            have hconst : Measurable (fun _ : T → ℝ => (if k ∈ S then p.coeff S else 0)) := measurable_const
            simpa [Pi.mul_def, ite_mul, zero_mul, mul_assoc] using hconst.mul hprod))
    simpa [H] using (hA.prodMk hB)
  -- Replace the RHS `(polySplitA/B on replaceOn s)` by `H` of the complement tuple, using congruence off `k`.
  have hAB :
      (fun ω : Ω n =>
        (Lindeberg.polySplitA p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
         Lindeberg.polySplitB p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        =
      (fun ω : Ω n => H (fun i : T =>
        LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)) := by
    funext ω
    -- Use `polySplit*_congr_of_eq_off` to replace the coordinate `k` by `0`.
    have hoff :
        ∀ i : Fin n, i ≠ k →
          (fun j : Fin n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i =
            extend0 (fun j : T =>
              LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i := by
      intro i hik
      simp [extend0, hik]
    have hA :=
      Lindeberg.polySplitA_congr_of_eq_off (p := p) (k := k) (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω))
        hoff
    have hB :=
      Lindeberg.polySplitB_congr_of_eq_off (p := p) (k := k) (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω))
        hoff
    simp [H, hA, hB]
  -- Similarly, the LHS is the projection of the singleton tuple to the coordinate `k`.
  have hx :
      (fun ω : Ω n =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s k ω)
        =
      fun ω : Ω n =>
        proj (fun i : ({k} : Finset (Fin n)) =>
          LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω) := by
    funext ω
    simp [proj, i0]
  have := ProbabilityTheory.IndepFun.comp hind_tuples hproj hH
  simpa [Function.comp_def, hx, hAB] using this

/-- The Gaussian coordinate `(ω k).2` is independent of the pair `(polySplitA, polySplitB)`
evaluated at the stage-`s` coordinates `replaceOn X Y s`. -/
lemma indep_gaussCoord_polySplits (hp0 : 0 ≤ p0) (hp1 : p0 ≤ 1)
    (p : MultilinearPoly n) (k : Fin n) (s : Finset (Fin n)) :
    IndepFun
      (fun ω : Ω n => (ω k).2)
      (fun ω : Ω n =>
        (Lindeberg.polySplitA p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
         Lindeberg.polySplitB p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
      (μΩ (n := n) p0) := by
  classical
  -- Coordinate independence on the product space.
  have hind_coord := iIndepFun_coord (n := n) (p0 := p0) hp0 hp1
  -- Tuples: singleton `{k}` vs complement `univ.erase k`.
  have hind_tuples :
      IndepFun
        (fun ω : Ω n => fun i : ({k} : Finset (Fin n)) => ω i)
        (fun ω : Ω n => fun i : (Finset.univ.erase k : Finset (Fin n)) => ω i)
        (μΩ (n := n) p0) := by
    have hdisj : Disjoint ({k} : Finset (Fin n)) (Finset.univ.erase k) := by
      simp
    have hmeas_coord : ∀ i : Fin n, Measurable (fun ω : Ω n => ω i) := fun i => measurable_pi_apply i
    simpa using
      (ProbabilityTheory.iIndepFun.indepFun_finset
        (S := ({k} : Finset (Fin n))) (T := (Finset.univ.erase k : Finset (Fin n)))
        hdisj hind_coord hmeas_coord)
  -- Project the singleton tuple to the Gaussian coordinate.
  let i0 : ({k} : Finset (Fin n)) := ⟨k, Finset.mem_singleton_self k⟩
  let projY : (({k} : Finset (Fin n)) → Coord) → ℝ := fun t => (t i0).2
  have hprojY : Measurable projY := by
    have heval : Measurable (fun t : ({k} : Finset (Fin n)) → Coord => t i0) := measurable_pi_apply i0
    simpa [Function.comp_def, projY] using (measurable_snd.comp heval)
  -- Build the RHS as a measurable function of the complement tuple.
  let T : Finset (Fin n) := Finset.univ.erase k
  let toRealCoord : Fin n → Coord → ℝ :=
    fun i c => if i ∈ s then c.2 else stdBool p0 c.1
  let extend0 : (T → Coord) → (Fin n → ℝ) :=
    fun t i => if hi : i = k then 0 else
      toRealCoord i (t ⟨i, by
        have : i ∈ T := by simp [T, Finset.mem_erase, hi]
        exact this⟩)
  let H : (T → Coord) → ℝ × ℝ :=
    fun t => (Lindeberg.polySplitA p k (extend0 t), Lindeberg.polySplitB p k (extend0 t))
  have hH : Measurable H := by
    classical
    have hcoord : ∀ i : Fin n, Measurable fun t : T → Coord => extend0 t i := by
      intro i
      by_cases hi : i = k
      · subst hi
        simp [extend0]
      · let iT : T := ⟨i, by
          have : i ∈ T := by simp [T, Finset.mem_erase, hi]
          exact this⟩
        have heval : Measurable (fun t : T → Coord => t iT) := measurable_pi_apply iT
        have htoReal : Measurable (toRealCoord i) := by
          by_cases his : i ∈ s
          · simpa [toRealCoord, his] using (measurable_snd : Measurable fun c : Coord => c.2)
          · have hstd : Measurable (stdBool p0) := by
              classical
              exact measurable_of_finite (stdBool p0)
            simpa [Function.comp_def, toRealCoord, his] using (hstd.comp measurable_fst)
        simpa [Function.comp_def, extend0, hi, iT] using (htoReal.comp heval)
    have hext : Measurable extend0 := by
      refine Measurable.of_eval (fun i => hcoord i)
    -- As in `indep_replaceOn_coord_polySplits`, measurability of `polySplitA/B` follows from finite sums/products.
    have hA : Measurable (fun t : T → Coord => Lindeberg.polySplitA p k (extend0 t)) := by
      classical
      unfold Lindeberg.polySplitA
      simpa using
        (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
          (f := fun S : Finset (Fin n) =>
            fun t : T → Coord =>
              (if k ∈ S then 0 else p.coeff S) * ∏ i ∈ S, (extend0 t) i)
          (by
            intro S hS
            have hprod :
                Measurable (fun t : T → Coord => ∏ i ∈ S, (extend0 t) i) := by
              refine Finset.measurable_prod S (fun i hiS => hcoord i)
            have hconst : Measurable (fun _ : T → Coord => (if k ∈ S then 0 else p.coeff S)) := measurable_const
            simpa [Pi.mul_def, ite_mul, zero_mul, mul_assoc] using hconst.mul hprod))
    have hB : Measurable (fun t : T → Coord => Lindeberg.polySplitB p k (extend0 t)) := by
      classical
      unfold Lindeberg.polySplitB
      simpa using
        (Finset.measurable_fun_sum (s := (Finset.univ : Finset (Finset (Fin n))))
          (f := fun S : Finset (Fin n) =>
            fun t : T → Coord =>
              (if k ∈ S then p.coeff S else 0) * ∏ i ∈ S.erase k, (extend0 t) i)
          (by
            intro S hS
            have hprod :
                Measurable (fun t : T → Coord => ∏ i ∈ S.erase k, (extend0 t) i) := by
              refine Finset.measurable_prod (S.erase k) (fun i hiS => hcoord i)
            have hconst : Measurable (fun _ : T → Coord => (if k ∈ S then p.coeff S else 0)) := measurable_const
            simpa [Pi.mul_def, ite_mul, zero_mul, mul_assoc] using hconst.mul hprod))
    simpa [H] using (hA.prodMk hB)
  -- Rewrite the RHS `(polySplitA,B)` as `H` of the complement tuple.
  have hAB :
      (fun ω : Ω n =>
        (Lindeberg.polySplitA p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω),
         Lindeberg.polySplitB p k (fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)))
        =
      (fun ω : Ω n => H (fun i : T => ω i)) := by
    funext ω
    have hoff :
        ∀ i : Fin n, i ≠ k →
          (fun j : Fin n => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s j ω) i =
            extend0 (fun j : T => ω j) i := by
      intro i hik
      -- If `i ≠ k`, the extension uses `toRealCoord` on `ω i`, matching `replaceOn`.
      simp [extend0, T, hik, LindebergTelescope.replaceOn, toRealCoord, X, Y]
    have hA :=
      Lindeberg.polySplitA_congr_of_eq_off (p := p) (k := k)
        (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => ω j)) hoff
    have hB :=
      Lindeberg.polySplitB_congr_of_eq_off (p := p) (k := k)
        (x := fun i => LindebergTelescope.replaceOn (n := n) (X n p0) (Y n) s i ω)
        (y := extend0 (fun j : T => ω j)) hoff
    simp [H, hA, hB]
  -- Also rewrite the LHS as `projY` of the singleton tuple.
  have hL :
      (fun ω : Ω n => (ω k).2) =
        fun ω : Ω n => projY (fun i : ({k} : Finset (Fin n)) => ω i) := by
    funext ω
    simp [projY, i0]
  have hcomp := ProbabilityTheory.IndepFun.comp hind_tuples hprojY hH
  simpa [Function.comp_def, hL, hAB] using hcomp

end Independence

end CubeGaussian

end
