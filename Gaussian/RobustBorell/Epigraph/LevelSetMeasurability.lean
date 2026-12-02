import Mathlib
import Gaussian.Perimeter.Coarea.LayerCake
import Gaussian.NoiseStability.BorellDefs
import Gaussian.NoiseOp.StronglyMeasurable
import Gaussian.RobustBorell.Epigraph.PerLevelL2FromSymmDiff

/-!
# Measurability of smoothed level-set distances in the level

The time-reversal step of Mossel–Neeman, *Robust optimality of Gaussian noise stability*, is
integrated over the level `u` of the superlevel sets `{f > u}`. This needs measurability in `u` of

* `u ↦ l2Dist (P_t 1_{f>u}) (P_t 1_B)` and `u ↦ l1Dist (P_t 1_{f>u}) (P_t 1_B)` for a halfspace
  `B = {x | ⟪a, x⟫ ≥ b}`,
* `u ↦ γⁿ({f > u} △ B)` for a measurable set `B`, and
* `u ↦ l2Dist (P_t 1_{f>u}) (P_t 1_{g>u})` and `u ↦ γⁿ({f > u} △ {g > u})` for a second
  measurable `g`.

For the halfspace both distances are a.e. strongly measurable for Lebesgue measure on `(0,1]`
(`aestronglyMeasurable_perlevel_l2Dist`, `aestronglyMeasurable_perlevel_l1Dist`), and the `l2Dist`
map is also measurable (`measurable_perlevel_l2Dist`); the other maps are measurable.

This file proves these from measurability of `f` (and `g`), through joint measurability of
`(u, x) ↦ P_t 1_{f>u}(x)`.
-/

namespace Gaussian.RobustBorell

open scoped BigOperators
open Real _root_.MeasureTheory

variable {n : ℕ}

noncomputable section

lemma gaussianIndicator_superlevelSet_eq
    (f : (Fin n → ℝ) → ℝ) (u : ℝ) (x : Fin n → ℝ) :
    gaussianIndicator (n := n) (Gaussian.superlevelSet (n := n) f u) x = if u < f x then 1 else 0 := by
  by_cases hu : u < f x <;> simp [gaussianIndicator, Gaussian.superlevelSet, setIndicator', hu]

lemma measurable_gaussianIndicator_superlevelSet_prod
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) :
    Measurable (fun p : (Fin n → ℝ) × ℝ =>
      gaussianIndicator (n := n) (Gaussian.superlevelSet (n := n) f p.2) p.1) := by
  -- This is the indicator of the measurable set `{(x,u) | u < f x}`.
  have hpred : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 < f p.1} := by
    have hf' : Measurable fun p : (Fin n → ℝ) × ℝ => f p.1 := hf.comp measurable_fst
    simpa using (measurable_snd.lt hf')
  have :
      (fun p : (Fin n → ℝ) × ℝ =>
        gaussianIndicator (n := n) (Gaussian.superlevelSet (n := n) f p.2) p.1) =
        fun p : (Fin n → ℝ) × ℝ => if p.2 < f p.1 then (1 : ℝ) else 0 := by
    funext p
    simp [gaussianIndicator_superlevelSet_eq]
  simpa [this] using (measurable_const.ite hpred measurable_const)

/-- For measurable `f`, `(u, x) ↦ P_t 1_{f>u}(x)` is jointly strongly measurable. -/
lemma stronglyMeasurable_ornsteinUhlenbeck_superlevel_prod
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f) (t : ℝ) :
    StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
      ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) := by
  classical
  unfold ornsteinUhlenbeck'
  let ρ : ℝ := Real.exp (-t)
  let σ : ℝ := Real.sqrt (1 - ρ ^ 2)
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

  -- The integrand on `(u,x,z)` is
  -- `gaussianIndicator (superlevelSet f u) (ρ*x + σ*z)`.
  let T : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) → (Fin n → ℝ) :=
    fun pxz i => ρ * pxz.1.2 i + σ * pxz.2 i

  have hT_cont : Continuous T := by
    apply continuous_pi
    intro i
    exact ((continuous_const.mul (continuous_apply i |>.comp (continuous_snd.comp continuous_fst))).add
      (continuous_const.mul (continuous_apply i |>.comp continuous_snd)))

  have h_integrand_meas :
      Measurable (fun pxz : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
        gaussianIndicator (n := n) (Gaussian.superlevelSet (n := n) f pxz.1.1) (T pxz)) := by
    -- Measurability of `(x,u) ↦ indicator(superlevelSet f u) x` and then compose with `T`.
    have hbase :
        Measurable (fun p : (Fin n → ℝ) × ℝ =>
          gaussianIndicator (n := n) (Gaussian.superlevelSet (n := n) f p.2) p.1) :=
      measurable_gaussianIndicator_superlevelSet_prod (n := n) (f := f) hf
    let S : ((ℝ × (Fin n → ℝ)) × (Fin n → ℝ)) → (Fin n → ℝ) × ℝ :=
      fun pxz => (T pxz, pxz.1.1)
    have hS : Measurable S := by
      refine Measurable.prodMk ?_ ?_
      · exact hT_cont.measurable
      · exact measurable_fst.comp measurable_fst
    simpa [S, Function.comp_def] using hbase.comp hS

  have h_integrand_sm :
      StronglyMeasurable
        (fun pxz : (ℝ × (Fin n → ℝ)) × (Fin n → ℝ) =>
          gaussianIndicator (n := n) (Gaussian.superlevelSet (n := n) f pxz.1.1) (T pxz)) :=
    h_integrand_meas.stronglyMeasurable

  -- Integrate out `z` to get strong measurability in `(u,x)`.
  have h_int :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ∫ z : Fin n → ℝ,
          gaussianIndicator (n := n) (Gaussian.superlevelSet (n := n) f p.1) (fun i => ρ * p.2 i + σ * z i)
          ∂γn) := by
    simpa [gaussianNoiseOp, ρ, σ, γn, T, Prod.snd, Prod.fst] using
      h_integrand_sm.integral_prod_right' (ν := γn)

  simpa [gaussianNoiseOp, ornsteinUhlenbeck', ρ, σ, γn] using h_int

/-- For measurable `f` and a halfspace `B = {x | ⟪a, x⟫ ≥ b}`, the map
`u ↦ l2Dist (P_t 1_{f>u}) (P_t 1_B)` is a.e. strongly measurable on `(0,1]`. -/
lemma aestronglyMeasurable_perlevel_l2Dist
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (a : Fin n → ℝ) (b : ℝ) (t : ℝ) :
    MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hB_meas : MeasurableSet ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

  -- Strong measurability of `(u,x) ↦ P_t 1_{f>u}(x)`.
  have hPt_super :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
    stronglyMeasurable_ornsteinUhlenbeck_superlevel_prod (n := n) (f := f) hf t

  -- Strong measurability of `x ↦ P_t 1_B(x)`.
  have hPtB :
      StronglyMeasurable
        (ornsteinUhlenbeck' n t (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
    unfold ornsteinUhlenbeck'
    exact stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
      (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))
      (measurable_const.indicator hB_meas)

  -- Strong measurability of the squared difference on `(u,x)`.
  have h_sq :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) -
          (ornsteinUhlenbeck' n t (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2)
        ) ^ 2) := by
    have hPtB_prod :
        StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t
            (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2) :=
      hPtB.comp_measurable measurable_snd
    have h_sq_meas :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) -
            (ornsteinUhlenbeck' n t (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2)
          ) ^ 2) := by
      have hPt_super_m :
          Measurable (fun p : ℝ × (Fin n → ℝ) =>
            ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
        hPt_super.measurable
      have hPtB_prod_m :
          Measurable (fun p : ℝ × (Fin n → ℝ) =>
            ornsteinUhlenbeck' n t
              (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2) :=
        hPtB_prod.measurable
      exact (hPt_super_m.sub hPtB_prod_m).pow_const 2
    exact h_sq_meas.stronglyMeasurable

  -- Now integrate out `x` to get strong measurability in `u` of the squared L2 distance.
  have h_int :
      StronglyMeasurable (fun u : ℝ =>
        ∫ x : Fin n → ℝ,
          ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x)
          ) ^ 2 ∂γn) := by
    simpa using h_sq.integral_prod_right (ν := γn)

  have h_meas :
      Measurable (fun u : ℝ =>
        Real.sqrt (∫ x : Fin n → ℝ,
          ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x)
          ) ^ 2 ∂γn)) :=
    (Real.continuous_sqrt.measurable.comp h_int.measurable)

  have : Measurable (fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) := by
    simpa [l2Dist, gaussianL2Distance', γn] using h_meas
  exact this.aestronglyMeasurable
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))

/-- For measurable `f` and a halfspace `B = {x | ⟪a, x⟫ ≥ b}`, the map
`u ↦ l2Dist (P_t 1_{f>u}) (P_t 1_B)` is measurable. -/
lemma measurable_perlevel_l2Dist
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (a : Fin n → ℝ) (b : ℝ) (t : ℝ) :
    Measurable
      (fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hB_meas : MeasurableSet ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)
  have hPt_super :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
    stronglyMeasurable_ornsteinUhlenbeck_superlevel_prod (n := n) (f := f) hf t
  have hPtB :
      StronglyMeasurable
        (ornsteinUhlenbeck' n t
          (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
    unfold ornsteinUhlenbeck'
    exact stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
      (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))
      (measurable_const.indicator hB_meas)
  have hPtB_prod :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ornsteinUhlenbeck' n t
          (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2) :=
    hPtB.comp_measurable measurable_snd
  have h_sq :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) -
          (ornsteinUhlenbeck' n t
            (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2)
        ) ^ 2) := by
    have hPt_super_m :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
      hPt_super.measurable
    have hPtB_m :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t
            (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2) :=
      hPtB_prod.measurable
    exact (hPt_super_m.sub hPtB_m).pow_const 2 |>.stronglyMeasurable
  have h_int :
      StronglyMeasurable (fun u : ℝ =>
        ∫ x : Fin n → ℝ,
          ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t
              (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x)
          ) ^ 2 ∂γn) := by
    simpa using h_sq.integral_prod_right (ν := γn)
  have h_meas :
      Measurable (fun u : ℝ =>
        Real.sqrt (∫ x : Fin n → ℝ,
          ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t
              (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x)
          ) ^ 2 ∂γn)) :=
    (Real.continuous_sqrt.measurable.comp h_int.measurable)
  simpa [l2Dist, gaussianL2Distance', γn] using h_meas

/-- For measurable `f` and a measurable set `B`, `u ↦ γⁿ({f > u} △ B)` is measurable. -/
lemma measurable_perlevel_gaussianMeasure'_symmDiff_superlevelSet
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B) :
    Measurable fun u : ℝ => gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hIndB_meas : Measurable (gaussianIndicator (n := n) B) := by
    classical
    unfold gaussianIndicator setIndicator'
    exact Measurable.ite hB measurable_const measurable_const
  have hIndB_meas_prod :
      Measurable (fun p : ℝ × (Fin n → ℝ) => gaussianIndicator (n := n) B p.2) :=
    hIndB_meas.comp measurable_snd
  have hIndA_meas_prod :
      Measurable (fun p : ℝ × (Fin n → ℝ) =>
        gaussianIndicator (n := n) (superlevelSet (n := n) f p.1) p.2) := by
    -- Swap `(x,u)` to `(u,x)`.
    have hbase :
        Measurable (fun p : (Fin n → ℝ) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1) :=
      measurable_gaussianIndicator_superlevelSet_prod (n := n) (f := f) hf
    simpa [Function.comp_def, Prod.swap] using hbase.comp measurable_swap
  let F : (ℝ × (Fin n → ℝ)) → ℝ :=
    fun p =>
      (gaussianIndicator (n := n) (superlevelSet (n := n) f p.1) p.2 -
        gaussianIndicator (n := n) B p.2) ^ 2
  have hF_meas : Measurable F := by
    simpa [F] using (hIndA_meas_prod.sub hIndB_meas_prod).pow_const 2
  have h_int :
      StronglyMeasurable (fun u : ℝ => ∫ x : Fin n → ℝ, F (u, x) ∂γn) := by
    -- integrate out `x`
    simpa using hF_meas.stronglyMeasurable.integral_prod_right (ν := γn)
  have h_meas_int : Measurable (fun u : ℝ => ∫ x : Fin n → ℝ, F (u, x) ∂γn) :=
    h_int.measurable
  have hEq :
      (fun u : ℝ => ∫ x : Fin n → ℝ, F (u, x) ∂γn) =
        fun u : ℝ => gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) := by
    funext u
    have hAu_meas : MeasurableSet (superlevelSet (n := n) f u) :=
      measurableSet_superlevelSet (n := n) hf u
    have hSymm_meas : MeasurableSet (symmDiff (superlevelSet (n := n) f u) B) :=
      (hAu_meas.diff hB).union (hB.diff hAu_meas)
    have hpoint :
        (fun x : Fin n → ℝ =>
          (gaussianIndicator (n := n) (superlevelSet (n := n) f u) x - gaussianIndicator (n := n) B x) ^ 2) =
            fun x : Fin n → ℝ => gaussianIndicator (n := n) (symmDiff (superlevelSet (n := n) f u) B) x := by
      funext x
      simpa [pow_two] using (gaussianIndicator_sub_sq_eq_symmDiff (n := n)
        (A := superlevelSet (n := n) f u) (B := B) x)
    have hmean :
        gaussianMean n (gaussianIndicator (n := n) (symmDiff (superlevelSet (n := n) f u) B)) =
          gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B) :=
      gaussianMean_gaussianIndicator (n := n) (A := symmDiff (superlevelSet (n := n) f u) B) hSymm_meas
    have hF_u :
        (fun x : Fin n → ℝ => F (u, x)) =
          fun x : Fin n → ℝ =>
            gaussianIndicator (n := n) (symmDiff (superlevelSet (n := n) f u) B) x := by
      simpa [F] using hpoint
    change (∫ x : Fin n → ℝ, F (u, x) ∂γn) =
      gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B)
    rw [hF_u]
    change gaussianMean n
        (gaussianIndicator (n := n) (symmDiff (superlevelSet (n := n) f u) B)) =
      gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) B)
    exact hmean
  simpa [hEq] using h_meas_int

/-- For measurable `f, g`, `u ↦ l2Dist (P_t 1_{f>u}) (P_t 1_{g>u})` is measurable. -/
lemma measurable_perlevel_l2Dist_superlevelSet_superlevelSet
    (f g : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g)
    (t : ℝ) :
    Measurable
      (fun u : ℝ =>
        l2Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) g u)))) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hPt_f :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
    stronglyMeasurable_ornsteinUhlenbeck_superlevel_prod (n := n) (f := f) hf t
  have hPt_g :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) g p.1)) p.2) :=
    stronglyMeasurable_ornsteinUhlenbeck_superlevel_prod (n := n) (f := g) hg t
  have h_sq :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) -
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) g p.1)) p.2)
        ) ^ 2) := by
    have hPt_f_m :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
      hPt_f.measurable
    have hPt_g_m :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) g p.1)) p.2) :=
      hPt_g.measurable
    exact (hPt_f_m.sub hPt_g_m).pow_const 2 |>.stronglyMeasurable
  have h_int :
      StronglyMeasurable (fun u : ℝ =>
        ∫ x : Fin n → ℝ,
          ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) g u)) x)
          ) ^ 2 ∂γn) := by
    simpa using h_sq.integral_prod_right (ν := γn)
  have h_meas :
      Measurable (fun u : ℝ =>
        Real.sqrt (∫ x : Fin n → ℝ,
          ( (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) g u)) x)
          ) ^ 2 ∂γn)) :=
    (Real.continuous_sqrt.measurable.comp h_int.measurable)
  simpa [l2Dist, gaussianL2Distance', γn] using h_meas

/-- For measurable `f, g`, `u ↦ γⁿ({f > u} △ {g > u})` is measurable. -/
lemma measurable_perlevel_gaussianMeasure'_symmDiff_superlevelSet_superlevelSet
    (f g : (Fin n → ℝ) → ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable fun u : ℝ =>
      gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hIndA_meas_prod :
      Measurable (fun p : ℝ × (Fin n → ℝ) =>
        gaussianIndicator (n := n) (superlevelSet (n := n) f p.1) p.2) := by
    have hbase :
        Measurable (fun p : (Fin n → ℝ) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) f p.2) p.1) :=
      measurable_gaussianIndicator_superlevelSet_prod (n := n) (f := f) hf
    simpa [Function.comp_def, Prod.swap] using hbase.comp measurable_swap
  have hIndB_meas_prod :
      Measurable (fun p : ℝ × (Fin n → ℝ) =>
        gaussianIndicator (n := n) (superlevelSet (n := n) g p.1) p.2) := by
    have hbase :
        Measurable (fun p : (Fin n → ℝ) × ℝ =>
          gaussianIndicator (n := n) (superlevelSet (n := n) g p.2) p.1) :=
      measurable_gaussianIndicator_superlevelSet_prod (n := n) (f := g) hg
    simpa [Function.comp_def, Prod.swap] using hbase.comp measurable_swap
  let F : (ℝ × (Fin n → ℝ)) → ℝ :=
    fun p =>
      (gaussianIndicator (n := n) (superlevelSet (n := n) f p.1) p.2 -
        gaussianIndicator (n := n) (superlevelSet (n := n) g p.1) p.2) ^ 2
  have hF_meas : Measurable F := by
    simpa [F] using (hIndA_meas_prod.sub hIndB_meas_prod).pow_const 2
  have h_int :
      StronglyMeasurable (fun u : ℝ => ∫ x : Fin n → ℝ, F (u, x) ∂γn) := by
    simpa using hF_meas.stronglyMeasurable.integral_prod_right (ν := γn)
  have h_meas_int : Measurable (fun u : ℝ => ∫ x : Fin n → ℝ, F (u, x) ∂γn) :=
    h_int.measurable
  have hEq :
      (fun u : ℝ => ∫ x : Fin n → ℝ, F (u, x) ∂γn) =
        fun u : ℝ => gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) := by
    funext u
    have hAu_meas : MeasurableSet (superlevelSet (n := n) f u) :=
      measurableSet_superlevelSet (n := n) hf u
    have hBu_meas : MeasurableSet (superlevelSet (n := n) g u) :=
      measurableSet_superlevelSet (n := n) hg u
    have hSymm_meas :
        MeasurableSet (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) :=
      (hAu_meas.diff hBu_meas).union (hBu_meas.diff hAu_meas)
    have hpoint :
        (fun x : Fin n → ℝ =>
          (gaussianIndicator (n := n) (superlevelSet (n := n) f u) x -
            gaussianIndicator (n := n) (superlevelSet (n := n) g u) x) ^ 2) =
            fun x : Fin n → ℝ =>
              gaussianIndicator (n := n) (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) x := by
      funext x
      simpa [pow_two] using (gaussianIndicator_sub_sq_eq_symmDiff (n := n)
        (A := superlevelSet (n := n) f u) (B := superlevelSet (n := n) g u) x)
    have hmean :
        gaussianMean n
            (gaussianIndicator (n := n)
              (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u))) =
          gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) :=
      gaussianMean_gaussianIndicator (n := n)
        (A := symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) hSymm_meas
    have hF_u :
        (fun x : Fin n → ℝ => F (u, x)) =
          fun x : Fin n → ℝ =>
            gaussianIndicator (n := n)
              (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u)) x := by
      simpa [F] using hpoint
    change (∫ x : Fin n → ℝ, F (u, x) ∂γn) =
      gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u))
    rw [hF_u]
    change gaussianMean n
        (gaussianIndicator (n := n)
          (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u))) =
      gaussianMeasure' n (symmDiff (superlevelSet (n := n) f u) (superlevelSet (n := n) g u))
    exact hmean
  simpa [hEq] using h_meas_int

/-- For measurable `f` and a halfspace `B = {x | ⟪a, x⟫ ≥ b}`, the map
`u ↦ l1Dist (P_t 1_{f>u}) (P_t 1_B)` is a.e. strongly measurable on `(0,1]`. -/
lemma aestronglyMeasurable_perlevel_l1Dist
    (f : (Fin n → ℝ) → ℝ) (hf : Measurable f)
    (a : Fin n → ℝ) (b : ℝ) (t : ℝ) :
    MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ =>
        l1Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b})))
      (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  classical
  let γn : MeasureTheory.Measure (Fin n → ℝ) :=
    MeasureTheory.Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)
  have hB_meas : MeasurableSet ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)) := by
    apply measurableSet_le measurable_const
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (measurable_pi_apply i)

  have hPt_super :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
    stronglyMeasurable_ornsteinUhlenbeck_superlevel_prod (n := n) (f := f) hf t

  have hPtB :
      StronglyMeasurable
        (ornsteinUhlenbeck' n t (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))) := by
    unfold ornsteinUhlenbeck'
    exact stronglyMeasurable_gaussianNoiseOp n (Real.exp (-t))
      (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ)))
      (measurable_const.indicator hB_meas)

  have h_abs :
      StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
        |(ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) -
          (ornsteinUhlenbeck' n t
            (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2)|) := by
    have hPtB_prod :
        StronglyMeasurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t
            (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2) :=
      hPtB.comp_measurable measurable_snd
    have hPt_super_m :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) :=
      hPt_super.measurable
    have hPtB_prod_m :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          ornsteinUhlenbeck' n t
            (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2) :=
      hPtB_prod.measurable
    have h_abs_meas :
        Measurable (fun p : ℝ × (Fin n → ℝ) =>
          |(ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f p.1)) p.2) -
            (ornsteinUhlenbeck' n t
              (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) p.2)|) :=
      (hPt_super_m.sub hPtB_prod_m).abs
    exact h_abs_meas.stronglyMeasurable

  have h_int :
      StronglyMeasurable (fun u : ℝ =>
        ∫ x : Fin n → ℝ,
          |(ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t
              (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x)|
          ∂γn) := by
    simpa using h_abs.integral_prod_right (ν := γn)

  have h_meas :
      Measurable (fun u : ℝ =>
        ∫ x : Fin n → ℝ,
          |(ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)) x) -
            (ornsteinUhlenbeck' n t
              (gaussianIndicator ({x : Fin n → ℝ | ∑ i : Fin n, a i * x i ≥ b} : Set (Fin n → ℝ))) x)|
          ∂γn) := h_int.measurable

  have : Measurable (fun u : ℝ =>
        l1Dist
          (ornsteinUhlenbeck' n t (gaussianIndicator (Gaussian.superlevelSet (n := n) f u)))
          (ornsteinUhlenbeck' n t (gaussianIndicator {x | ∑ i : Fin n, a i * x i ≥ b}))) := by
    simpa [l1Dist, gaussianL1Distance', γn] using h_meas
  exact this.aestronglyMeasurable
    (μ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 1))

end

end Gaussian.RobustBorell
