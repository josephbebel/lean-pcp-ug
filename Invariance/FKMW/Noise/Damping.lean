import Invariance.FKMW.Theorem.Tex
import Slice.Fourier.Noise.HeatRegularization
open Finset Invariance.FKMW Slice.Fourier

/-!
# Degree damping on the slice

`dampOp c f = ∑_s c_s f^{=s}`. With `c_s = ρ^s` this is the heat operator `heatOp ρ`, and with
`c_s = ρ^s 1_{s ≤ d}` it is the regularization `regularize ρ d`. Damping by coefficients `|c_s| ≤ 1`
does not increase `L²` norm, variance (when `c_0 = 1`) or slice influences.
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Slice Probability

/-- Spectral damping `∑_s c_s f^{=s}` of a slice function. -/
def dampOp {n r : ℕ} (c : ℕ → ℝ) (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => ∑ s ∈ Finset.range (maxDeg n r + 1), c s * degreeProj s f S

/-- Damping with `c_s = ρ^s` is the heat operator `heatOp ρ`. -/
theorem dampOp_heatOp {n r : ℕ} (ρ : ℝ) (f : Slice n r → ℝ) :
    dampOp (fun s => ρ ^ s) f = heatOp ρ f := rfl

section Aux

variable {n r : ℕ}

/-- `degreeProj s` commutes with finite sums of functions. -/
lemma degreeProj_sum_fun {ι : Type*} (s : ℕ) (t : Finset ι) (g : ι → Slice n r → ℝ) :
    degreeProj (m := n) (k := r) s (fun S => ∑ u ∈ t, g u S) =
      fun S => ∑ u ∈ t, degreeProj (m := n) (k := r) s (g u) S := by
  classical
  have h := map_sum (SnCommutant.degreeProjOp (n := n) (r := r) s) g t
  simp only [SnCommutant.degreeProjOp_apply] at h
  have e : (fun S => ∑ u ∈ t, g u S) = ∑ u ∈ t, g u := by
    funext S; simp [Finset.sum_apply]
  rw [e]
  funext S
  simpa [Finset.sum_apply] using congrFun h S

lemma degreeProj_sub_fun (s : ℕ) (f g : Slice n r → ℝ) :
    degreeProj (m := n) (k := r) s (fun S => f S - g S) =
      fun S => degreeProj (m := n) (k := r) s f S - degreeProj (m := n) (k := r) s g S := by
  classical
  have h := map_sub (SnCommutant.degreeProjOp (n := n) (r := r) s) f g
  simp only [SnCommutant.degreeProjOp_apply] at h
  funext S
  exact congrFun h S

lemma l2NormSq_smul_fun (c : ℝ) (g : Slice n r → ℝ) :
    l2NormSq (n := n) (m := r) (fun S => c * g S) = c ^ 2 * l2NormSq (n := n) (m := r) g := by
  unfold l2NormSq l2Inner avg
  have h : ∀ S : Slice n r, c * g S * (c * g S) = c ^ 2 * (g S * g S) := fun S => by ring
  simp_rw [h]
  rw [← Finset.mul_sum]
  ring

lemma nonempty_slice (hr : 0 < r) (hrn : r < n) : Nonempty (Slice n r) :=
  ⟨⟨baseSet n r, _root_.Slice.Fourier.baseSet_card n r hr hrn⟩⟩

/-- On degrees `s ≤ maxDeg`, `degreeProj s` of a damped function is the damped component. -/
lemma degreeProj_dampOp_of_le (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (f : Slice n r → ℝ)
    (s : ℕ) (hs : s ≤ maxDeg n r) :
    degreeProj (m := n) (k := r) s (dampOp c f) = fun S => c s * degreeProj s f S := by
  classical
  unfold dampOp
  rw [degreeProj_sum_fun s (Finset.range (maxDeg n r + 1))
    (fun t S => c t * degreeProj t f S)]
  funext S
  rw [Finset.sum_eq_single s]
  · rw [SpectralUtils.degreeProj_smul]
    simp only [degreeProj_idempotent hr hrn s hs f]
  · intro t ht hts
    have ht' : t ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [SpectralUtils.degreeProj_smul]
    have h0 := degreeProj_orthog hr hrn s t (Ne.symm hts) hs ht' f
    simp [h0]
  · intro hs'
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hs)) hs'

lemma degreeProj_dampOp_of_gt (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (f : Slice n r → ℝ)
    (s : ℕ) (hs : maxDeg n r < s) :
    degreeProj (m := n) (k := r) s (dampOp c f) = 0 :=
  SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn s hs _

lemma l2NormSq_dampOp_eq (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (f : Slice n r → ℝ) :
    l2NormSq (n := n) (m := r) (dampOp c f) =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        c s ^ 2 * l2NormSq (n := n) (m := r) (degreeProj s f) := by
  have := nonempty_slice hr hrn
  rw [l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn (dampOp c f)]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  rw [degreeProj_dampOp_of_le hr hrn c f s hs', l2NormSq_smul_fun]

/-- `dampOp c` commutes with the action `permAct σ` of a coordinate permutation. -/
lemma dampOp_permAct (c : ℕ → ℝ) (σ : Equiv.Perm (Fin n))
    (f : Slice n r → ℝ) :
    permAct (m := n) (k := r) σ (dampOp c f) = dampOp c (permAct (m := n) (k := r) σ f) := by
  funext S
  have hS : permAct (m := n) (k := r) σ (dampOp c f) S =
      ∑ s ∈ Finset.range (maxDeg n r + 1), c s * degreeProj s f (permOnSlice σ⁻¹ S) := rfl
  rw [hS]
  unfold dampOp
  refine Finset.sum_congr rfl fun s _ => ?_
  have key := congrFun (degreeProj_permAct (m := n) (k := r) σ s f) S
  rw [key]
  rfl

lemma dampOp_sub (c : ℕ → ℝ) (f g : Slice n r → ℝ) :
    dampOp c (fun S => f S - g S) = fun S => dampOp c f S - dampOp c g S := by
  funext S
  unfold dampOp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [degreeProj_sub_fun]
  ring

end Aux

/-- Damping with `c_s = ρ^s 1_{s ≤ d}` is the regularization `regularize ρ d`. -/
theorem dampOp_regularize {n r : ℕ} (ρ : ℝ) (d : ℕ) (f : Slice n r → ℝ) :
    dampOp (fun s => if s ≤ d then ρ ^ s else 0) f = regularize ρ d f := by
  funext S
  unfold dampOp regularize
  have hset : Finset.range (min (d + 1) (maxDeg n r + 1)) =
      (Finset.range (maxDeg n r + 1)).filter (fun s => s ≤ d) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_filter, lt_min_iff]
    omega
  rw [hset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ≤ d <;> simp [h]

/-- The tail `heatOp ρ f - regularize ρ d f` is the damping with coefficients `ρ^s 1_{s > d}`. -/
theorem heatOp_sub_regularize {n r : ℕ} (ρ : ℝ) (d : ℕ) (f : Slice n r → ℝ) :
    (fun S => heatOp ρ f S - regularize ρ d f S) =
      dampOp (fun s => if s ≤ d then 0 else ρ ^ s) f := by
  funext S
  rw [← dampOp_regularize]
  unfold dampOp heatOp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ≤ d <;> simp [h]

/-- Damping with `|c_s| ≤ 1` does not increase the squared `L²` norm. -/
theorem l2NormSq_dampOp_le {n r : ℕ} (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ)
    (hc : ∀ s, |c s| ≤ 1) (f : Slice n r → ℝ) :
    l2NormSq (dampOp c f) ≤ l2NormSq f := by
  have := nonempty_slice hr hrn
  rw [l2NormSq_dampOp_eq hr hrn c f, l2NormSq_eq_sum_degreeProj_l2NormSq hr hrn f]
  refine Finset.sum_le_sum fun s _ => ?_
  have h1 : c s ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hc s)
  have h2 : 0 ≤ l2NormSq (n := n) (m := r) (degreeProj s f) := by
    unfold l2NormSq l2Inner avg
    exact div_nonneg (Finset.sum_nonneg fun S _ => mul_self_nonneg _) (by positivity)
  nlinarith

/-- Damping with `|c_s| ≤ 1` and `c_0 = 1` does not increase the variance. -/
theorem variance_dampOp_le {n r : ℕ} (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ)
    (hc : ∀ s, |c s| ≤ 1) (hc0 : c 0 = 1) (f : Slice n r → ℝ) :
    avg (fun S => dampOp c f S ^ 2) - (avg (dampOp c f)) ^ 2 ≤
      avg (fun S => f S ^ 2) - (avg f) ^ 2 := by
  have := nonempty_slice hr hrn
  have hmean : avg (dampOp c f) = avg f := by
    have h1 := degreeProj_dampOp_of_le hr hrn c f 0 (Nat.zero_le _)
    rw [SpectralUtils.degreeProj_zero_eq_avg hr hrn] at h1
    have h2 := congrFun h1 (Classical.choice ‹Nonempty (Slice n r)›)
    rw [SpectralUtils.degreeProj_zero_eq_avg hr hrn f] at h2
    simpa [hc0] using h2
  have hle := l2NormSq_dampOp_le hr hrn c hc f
  have hsq : ∀ g : Slice n r → ℝ, avg (fun S => g S ^ 2) = l2NormSq (n := n) (m := r) g := by
    intro g
    unfold l2NormSq l2Inner
    congr 1
    funext S
    ring
  rw [hsq, hsq, hmean]
  linarith

/-- Damping does not increase slice influences. -/
theorem sliceInfluence_dampOp_le {n r : ℕ} (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ)
    (hc : ∀ s, |c s| ≤ 1) (f : Slice n r → ℝ) (i : Fin n) :
    sliceInfluence (dampOp c f) i ≤ sliceInfluence f i := by
  classical
  have := nonempty_slice hr hrn
  have hpair : ∀ (g : Slice n r → ℝ) (j : Fin n),
      pairwiseSliceInfluence g i j =
        l2NormSq (n := n) (m := r)
          (fun S => g S - permAct (m := n) (k := r) (Equiv.swap i j) g S) := by
    intro g j
    rw [pairwiseSliceInfluence_eq_avg_sub_permOnSlice_swap_sq]
    unfold l2NormSq l2Inner
    congr 1
    funext S
    simp [permAct, Equiv.swap_inv, pow_two]
  unfold sliceInfluence
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun j _ => ?_
  rw [hpair, hpair]
  have hdiff : (fun S => dampOp c f S - permAct (m := n) (k := r) (Equiv.swap i j) (dampOp c f) S)
      = dampOp c (fun S => f S - permAct (m := n) (k := r) (Equiv.swap i j) f S) := by
    rw [dampOp_sub, dampOp_permAct]
  rw [hdiff]
  exact l2NormSq_dampOp_le hr hrn c hc _

/-- If `c_s = 0` for all `s > d`, then `dampOp c f` has no component of degree above `d`. -/
theorem degreeProj_dampOp_eq_zero {n r : ℕ} (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (d : ℕ)
    (hc : ∀ s, d < s → c s = 0) (f : Slice n r → ℝ) :
    ∀ s : ℕ, d < s → degreeProj s (dampOp c f) = 0 := by
  intro s hs
  by_cases hsm : s ≤ maxDeg n r
  · rw [degreeProj_dampOp_of_le hr hrn c f s hsm]
    funext S
    simp [hc s hs]
  · exact degreeProj_dampOp_of_gt hr hrn c f s (Nat.lt_of_not_le hsm)

end

end

end

end Invariance.FKMW
