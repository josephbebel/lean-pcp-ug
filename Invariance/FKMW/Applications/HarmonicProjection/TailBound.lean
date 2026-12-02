import Invariance.FKMW.Applications.HarmonicProjection.Main
import Invariance.FKMW.Noise.Damping
import Invariance.FKMW.Noise.TailLipschitz
import Invariance.FKMW.L2Invariance.Main

/-!
# A tail lower bound for slice juntas

This file proves `degree_gt_k_tail_lower_bound`, the input to the proof of Theorem 8.5
(Kindler–Safra on the slice) of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the slice*:
for `0 < p ≤ 1/2`, a `±1`-valued function on the slice of density `p` that depends only on `S ∩ J`
(`|J| ≤ M`) and does not have degree at most `k` has `‖h^{>k}‖² ≥ c(p,k,M) > 0` once `n` is large.

The proof writes `h` as the restriction of a cube junta `G` on `J`. The harmonic projection theorem
(Theorem 4.3 of the paper) shows that the `μ_p`-mass of the harmonic extension of `h^{>k}` is at
least a quarter of the Fourier mass of `G` above level `k` (`highPart_cube_mass`), and L² invariance
moves this back to the slice. The cube mass is bounded below uniformly in `n` by
`cube_junta_highMass_lower_bound`, because after relabelling `J` the function `G` is one of
finitely many Boolean functions on `{0,1}^m`, `m ≤ M`.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Slice Boolean Probability

open scoped BigOperators

noncomputable section

section Parts

variable {n r : ℕ}

/-- `h` depends only on `S ∩ J`: two slice points with the same intersection with `J` get the same
value. This implies `SliceDependsOn J h`. -/
def DependsOnInter (J : Finset (Fin n)) (h : Slice n r → ℝ) : Prop :=
  ∀ S T : Slice n r, S.1 ∩ J = T.1 ∩ J → h S = h T

lemma lowPart_eq_dampOp_cor (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) :
    lowPart k f = Invariance.FKMW.dampOp (fun s => if s ≤ k then 1 else 0) f := by
  classical
  funext S
  unfold lowPart Invariance.FKMW.dampOp
  have h0 : ∀ s, maxDeg n r < s → degreeProj (m := n) (k := r) s f S = 0 := by
    intro s hs
    rw [SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn s hs f]; rfl
  set T := Finset.range (k + maxDeg n r + 1)
  have e1 : ∑ s ∈ Finset.range (k + 1), degreeProj s f S =
      ∑ s ∈ T, if s ≤ k then degreeProj s f S else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext s; simp [T]; omega
  have e2 : ∑ s ∈ Finset.range (maxDeg n r + 1), (if s ≤ k then (1 : ℝ) else 0) * degreeProj s f S =
      ∑ s ∈ T, if s ≤ k then degreeProj s f S else 0 := by
    have : ∀ s, (if s ≤ k then (1 : ℝ) else 0) * degreeProj s f S =
        if s ≤ k then degreeProj s f S else 0 := by
      intro s; split_ifs <;> simp
    simp_rw [this]
    refine Finset.sum_subset ?_ ?_
    · intro s hs; simp [T] at hs ⊢; omega
    · intro s hsT hsn
      have : maxDeg n r < s := by simp at hsn; omega
      simp [h0 s this]
  rw [e1, e2]

lemma highPart_eq_dampOp_cor (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) :
    highPart k f = Invariance.FKMW.dampOp (fun s => if s ≤ k then 0 else 1) f := by
  classical
  have hne := Invariance.FKMW.nonempty_slice hr hrn
  funext S
  have hres := congrFun (degreeProj_sum_eq hr hrn f) S
  have hlow := congrFun (lowPart_eq_dampOp_cor hr hrn k f) S
  unfold highPart
  unfold Invariance.FKMW.dampOp at hlow ⊢
  rw [hlow]
  have : ∀ s, (if s ≤ k then (0 : ℝ) else 1) * degreeProj s f S =
      degreeProj s f S - (if s ≤ k then (1 : ℝ) else 0) * degreeProj s f S := by
    intro s; split_ifs <;> simp
  simp_rw [this]
  rw [Finset.sum_sub_distrib, hres]

/-- `degreeProj s` of a damped function, for every `s`. -/
lemma degreeProj_dampOp_all (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (f : Slice n r → ℝ) (s : ℕ) :
    degreeProj (m := n) (k := r) s (Invariance.FKMW.dampOp c f) = fun S => c s * degreeProj s f S := by
  by_cases hs : s ≤ maxDeg n r
  · exact Invariance.FKMW.degreeProj_dampOp_of_le hr hrn c f s hs
  · have hs' : maxDeg n r < s := not_le.mp hs
    rw [Invariance.FKMW.degreeProj_dampOp_of_gt hr hrn c f s hs',
      SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn s hs' f]
    funext S; simp

lemma degreeProj_highPart_of_gt (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) (s : ℕ)
    (hs : k < s) : degreeProj (m := n) (k := r) s (highPart k f) = degreeProj s f := by
  rw [highPart_eq_dampOp_cor hr hrn, degreeProj_dampOp_all hr hrn]
  funext S
  simp [Nat.not_le.mpr hs]

lemma degreeProj_highPart_of_le (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) (s : ℕ)
    (hs : s ≤ k) : degreeProj (m := n) (k := r) s (highPart k f) = 0 := by
  rw [highPart_eq_dampOp_cor hr hrn, degreeProj_dampOp_all hr hrn]
  funext S
  simp [hs]

lemma degreeProj_lowPart_of_gt (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ) (s : ℕ)
    (hs : k < s) : degreeProj (m := n) (k := r) s (lowPart k f) = 0 := by
  rw [lowPart_eq_dampOp_cor hr hrn, degreeProj_dampOp_all hr hrn]
  funext S
  simp [Nat.not_le.mpr hs]

/-- `highPart` kills functions of degree at most `k`. -/
lemma highPart_eq_zero_of_degree_le (hr : 0 < r) (hrn : r < n) (k : ℕ) (f : Slice n r → ℝ)
    (hf : HasDegreeAtMost k f) : highPart k f = 0 := by
  rw [highPart_eq_dampOp_cor hr hrn]
  funext S
  unfold Invariance.FKMW.dampOp
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : s ≤ k
  · simp [hs]
  · rw [hf s (Nat.lt_of_not_le hs)]; simp

lemma highPart_add (hr : 0 < r) (hrn : r < n) (k : ℕ) (a b : Slice n r → ℝ) :
    highPart k (fun S => a S + b S) = fun S => highPart k a S + highPart k b S := by
  classical
  rw [highPart_eq_dampOp_cor hr hrn, highPart_eq_dampOp_cor hr hrn, highPart_eq_dampOp_cor hr hrn]
  funext S
  unfold Invariance.FKMW.dampOp
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : degreeProj (m := n) (k := r) s (fun S => a S + b S) =
      fun S => degreeProj s a S + degreeProj s b S := by
    have := degreeProj_map_add (n := n) (r := r) (d := s) a b
    exact this
  rw [h]; ring

end Parts

section Cube

variable {n : ℕ}

/-- A multilinear polynomial evaluated on the cube is a combination of cube characters whose
coefficients vanish above the degree of the polynomial. -/
lemma eval_ind_eq_sum_cubeCharacter (P : MultilinearPoly n) (p : ℝ) (hp_pos : 0 < p)
    (hp_lt_one : p < 1) :
    ∃ R : Finset (Fin n) → ℝ,
      (∀ x : Fin n → Bool, P.eval (fun i => if x i then 1 else 0) =
        ∑ B : Finset (Fin n), R B * Boolean.MultilinearPoly.cubeCharacter n p B x) ∧
      ∀ B : Finset (Fin n), (∀ T : Finset (Fin n), B ⊆ T → P.coeff T = 0) → R B = 0 := by
  classical
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  set c : ℝ := Real.sqrt (p * (1 - p)) with hc
  have hc_ne : c ≠ 0 := Real.sqrt_ne_zero'.mpr hp1p_pos
  set R : MultilinearPoly n := MultilinearPoly.scaleByCard c (shiftPoly p P) with hR
  have hRz : ∀ z : Fin n → ℝ, R.eval z = P.eval (fun i => c * z i + p) := by
    intro z
    rw [hR, MultilinearPoly.eval_scaleByCard, eval_shiftPoly]
  refine ⟨fun B => R.coeff B, ?_, ?_⟩
  · intro x
    have : P.eval (fun i => if x i then 1 else 0) =
        R.eval (fun i => ((if x i then 1 else 0) - p) / c) := by
      rw [hRz]
      congr 1
      funext i
      field_simp
      ring
    rw [this]
    simp [MultilinearPoly.eval, Boolean.MultilinearPoly.cubeCharacter, hc]
  · intro B hB
    rw [hR]
    simp only [MultilinearPoly.scaleByCard_coeff, shiftPoly]
    rw [Finset.sum_eq_zero]
    · simp
    · intro T _
      split_ifs with hBT
      · rw [hB T hBT]; simp
      · rfl

lemma cubeFourierCoeff_eval_ind_eq_zero (P : MultilinearPoly n) (k : ℕ)
    (hP : MultilinearPoly.hasDegreeAtMost P k) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (A : Finset (Fin n)) (hA : k < A.card) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p (fun x => P.eval (fun i => if x i then 1 else 0)) A = 0 := by
  classical
  obtain ⟨R, hRe, hR0⟩ := eval_ind_eq_sum_cubeCharacter P p hp_pos hp_lt_one
  have h1 := Boolean.MultilinearPoly.cubeFourierCoeff_sum_cubeCharacter n p hp_pos hp_lt_one
    (Finset.univ : Finset (Finset (Fin n))) R A
  have h2 : (fun x : Fin n → Bool => P.eval (fun i => if x i then 1 else 0)) =
      fun x => ∑ T ∈ (Finset.univ : Finset (Finset (Fin n))), R T *
        Boolean.MultilinearPoly.cubeCharacter n p T x := by
    funext x; exact hRe x
  rw [h2, h1]
  simp only [Finset.mem_univ, ite_true]
  apply hR0
  intro T hAT
  apply hP
  exact lt_of_lt_of_le hA (Finset.card_le_card hAT)

end Cube

section Reduction

variable {n r : ℕ}

/-- The restriction `T ↦ G(1_T)` of a cube function `G` to the slice. -/
def sliceOfCube (G : (Fin n → Bool) → ℝ) : Slice n r → ℝ :=
  fun T => G (fun i => decide (i ∈ T.1))

lemma hasDegreeAtMost_sliceOfCube_sum (hr : 0 < r) (hrn : r < n) (p : ℝ) (hp : p = r / n)
    (s : Finset (Finset (Fin n))) (a : Finset (Fin n) → ℝ) (d : ℕ)
    (hs : ∀ A ∈ s, A.card ≤ d) :
    HasDegreeAtMost d (sliceOfCube (r := r)
      (fun x => ∑ A ∈ s, a A * Boolean.MultilinearPoly.cubeCharacter n p A x)) := by
  classical
  intro t ht
  have h1 : degreeProj (m := n) (k := r) t (sliceOfCube (r := r)
      (fun x => ∑ A ∈ s, a A * Boolean.MultilinearPoly.cubeCharacter n p A x)) =
      fun T => ∑ A ∈ s, degreeProj (m := n) (k := r) t
        (fun T' : Slice n r => a A * Boolean.MultilinearPoly.cubeCharacter n p A
          (fun i => decide (i ∈ T'.1))) T := by
    exact Invariance.FKMW.degreeProj_sum_fun (n := n) (r := r) t s
      (fun A T' => a A * Boolean.MultilinearPoly.cubeCharacter n p A (fun i => decide (i ∈ T'.1)))
  rw [h1]
  funext T
  apply Finset.sum_eq_zero
  intro A hA
  have h2 : degreeProj (m := n) (k := r) t (fun T' : Slice n r => a A *
      Boolean.MultilinearPoly.cubeCharacter n p A (fun i => decide (i ∈ T'.1))) =
      a A • degreeProj t (fun T' : Slice n r =>
        Boolean.MultilinearPoly.cubeCharacter n p A (fun i => decide (i ∈ T'.1))) := by
    exact degreeProj_map_smul (n := n) (r := r) (d := t) (a A) _
  have h3 := degreeProj_cubeCharacter_slice_eq_zero_of_gt (n := n) (r := r) hr hrn p hp A t
    (lt_of_le_of_lt (hs A hA) ht)
  rw [h2]
  simp only at h3
  rw [h3]
  simp

lemma cubeL2Sq_add_ge {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a v : (Fin n → Bool) → ℝ) :
    cubeL2Sq n p a / 2 - cubeL2Sq n p v ≤ cubeL2Sq n p (fun x => a x + v x) := by
  classical
  unfold cubeL2Sq
  have hw : ∀ x : Fin n → Bool, 0 ≤ ∏ i : Fin n, (if x i then p else 1 - p) := by
    intro x
    exact Finset.prod_nonneg fun i _ => by split_ifs <;> linarith
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h1 : (a x ^ 2 * (∏ i : Fin n, if x i then p else 1 - p)) / 2 -
      v x ^ 2 * (∏ i : Fin n, if x i then p else 1 - p) =
      (a x ^ 2 / 2 - v x ^ 2) * (∏ i : Fin n, if x i then p else 1 - p) := by ring
  rw [h1]
  exact mul_le_mul_of_nonneg_right (by simp only []; nlinarith [sq_nonneg (a x + 2 * v x)]) (hw x)

lemma decide_half_ind (b : Bool) : decide ((1 : ℝ) / 2 < if b then 1 else 0) = b := by
  cases b <;> norm_num

/-- Core analytic estimate: the `μ_p`-mass of the harmonic extension of `g^{>k}` is at least a
quarter of the high Fourier mass of the cube function whose slice restriction is `g`. -/
lemma highPart_cube_mass {k : ℕ} {p : ℝ}
    (hr : 0 < r) (hrn : r < n) (hp : p = r / n) (hp_pos : 0 < p) (hp_half : p ≤ 1 / 2)
    (J : Finset (Fin n)) (hdr : J.card ≤ r) (hdnr : J.card ≤ n - r)
    (hkr : k ≤ r) (hknr : k ≤ n - r)
    (hn_large_d : (n : ℝ) ≥ (J.card : ℝ) ^ 2 * (2 : ℝ) ^ J.card / (p * (1 - p)))
    (hε : (32 : ℝ) * ((J.card : ℝ) ^ 2 * 2 ^ J.card / (p * (1 - p) * n)) ≤ 1 / 4)
    (s_hi : Finset (Finset (Fin n))) (hs : ∀ A ∈ s_hi, A ⊆ J ∧ k < A.card)
    (c : Finset (Fin n) → ℝ) :
    (∑ A ∈ s_hi, (c A) ^ 2) / 4 ≤
      cubeL2Sq n p (fun x => harmonicExtension
        (highPart k (sliceOfCube (r := r)
          (fun y => ∑ A ∈ s_hi, c A * Boolean.MultilinearPoly.cubeCharacter n p A y)))
        (fun i => if x i then 1 else 0)) := by
  classical
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have hp1p : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hn_pos : 0 < n := lt_of_lt_of_le hr hrn.le
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  set ω := Boolean.MultilinearPoly.cubeCharacter n p with hω
  set w := ∑ A ∈ s_hi, (c A) ^ 2 with hw
  have hw0 : 0 ≤ w := Finset.sum_nonneg fun A _ => sq_nonneg _
  let Ghi : (Fin n → Bool) → ℝ := fun x => ∑ A ∈ s_hi, c A * ω A x
  set g := sliceOfCube (r := r) Ghi with hg
  set u := highPart k g with hu
  set Lf := lowPart k g with hLf
  have hHEu : harmonicExtension u = fun x => harmonicExtension g x - harmonicExtension Lf x := by
    have : u = fun S => g S - Lf S := rfl
    rw [this]; exact Invariance.FKMW.harmonicExtension_sub_fun hrn.le g Lf
  have hLdeg : MultilinearPoly.hasDegreeAtMost (toMultilinearPoly (harmonicExtension Lf)) k :=
    harmonicExtension_hasDegreeAtMost Lf k
      (by unfold harmonicExtensionDegree; exact le_min hkr hknr)
      (fun s hs => degreeProj_lowPart_of_gt hr hrn k g s hs)
  set P := toMultilinearPoly (harmonicExtension Lf) with hP
  have hPe : ∀ x, P.eval x = harmonicExtension Lf x := fun x =>
    toMultilinearPoly_eval_eq_of_multilinear (harmonicExtension_spec Lf).multilinear x
  let ind : (Fin n → Bool) → Fin n → ℝ := fun x i => if x i then 1 else 0
  let a : (Fin n → Bool) → ℝ := fun x => Ghi x - P.eval (ind x)
  let v : (Fin n → Bool) → ℝ := fun x => harmonicExtension g (ind x) - Ghi x
  have hsum : ∀ x, harmonicExtension u (ind x) = a x + v x := by
    intro x
    rw [hHEu]
    simp only [a, v, hPe]
    ring
  have hcoeffGhi : ∀ A ∈ s_hi, Boolean.MultilinearPoly.cubeFourierCoeff n p Ghi A = c A := by
    intro A hA
    have := Boolean.MultilinearPoly.cubeFourierCoeff_sum_cubeCharacter n p hp_pos hp_lt_one s_hi c A
    simpa [Ghi, ω, hA] using this
  have hcoeff_a : ∀ A ∈ s_hi, Boolean.MultilinearPoly.cubeFourierCoeff n p a A = c A := by
    intro A hA
    have hAk : k < A.card := (hs A hA).2
    have h1 : Boolean.MultilinearPoly.cubeFourierCoeff n p a A =
        Boolean.MultilinearPoly.cubeFourierCoeff n p Ghi A -
        Boolean.MultilinearPoly.cubeFourierCoeff n p (fun x => P.eval (ind x)) A :=
      Boolean.MultilinearPoly.cubeFourierCoeff_sub n p Ghi (fun x => P.eval (ind x)) A
    rw [h1, hcoeffGhi A hA, cubeFourierCoeff_eval_ind_eq_zero P k hLdeg p hp_pos hp_lt_one A hAk]
    ring
  have hmass : w ≤ cubeL2Sq n p a := by
    rw [Boolean.cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one a]
    calc w = ∑ A ∈ s_hi, (Boolean.MultilinearPoly.cubeFourierCoeff n p a A) ^ 2 := by
          rw [hw]; exact Finset.sum_congr rfl fun A hA => by rw [hcoeff_a A hA]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => sq_nonneg _)
  have hGhidep : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → Ghi x = Ghi y := by
    intro x y hxy
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAJ : A ⊆ J := (hs A hA).1
    congr 1
    simp only [hω, Boolean.MultilinearPoly.cubeCharacter]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hxy i (hAJ hi)]
  have hmassGhi : cubeL2Sq n p Ghi = w :=
    Boolean.MultilinearPoly.cubeL2Sq_eq_sum_sq_of_eq_sum_cubeCharacter n p hp_pos hp_lt_one Ghi s_hi c
      (fun x => rfl)
  let Gext : (Fin n → ℝ) → ℝ := fun x => Ghi (fun i => decide (1 / 2 < x i))
  have hGext_dep : ∀ x y : Fin n → ℝ, (∀ i ∈ J, x i = y i) → Gext x = Gext y := by
    intro x y hxy
    apply hGhidep
    intro i hi
    simp [hxy i hi]
  have hP1 := harmonic_projection_approximation_explicit (n := n) (r := r) (d := J.card) hn_pos
    hrn.le hdr hdnr p hp hp_pos hp_half hn_large_d Gext J rfl hGext_dep
  simp only at hP1
  have hfC : (fun x : Fin n → Bool => Gext (fun i => if x i then (1 : ℝ) else 0)) = Ghi := by
    funext x
    simp only [Gext, decide_half_ind]
  have hfT : (fun T : Slice n r => Gext (fun i => if i ∈ T.1 then (1 : ℝ) else 0)) = g := by
    funext T
    have : (fun i => decide ((1 : ℝ) / 2 < if i ∈ T.1 then 1 else 0)) =
        fun i => decide (i ∈ T.1) := by
      funext i; by_cases hi : i ∈ T.1 <;> (simp [hi]; try norm_num)
    simp only [Gext, hg, sliceOfCube]
    rw [one_div] at this ⊢
    rw [this]
  have e1 : ∀ x : Fin n → Bool, Gext (fun i => if x i then (1 : ℝ) else 0) = Ghi x :=
    fun x => congrFun hfC x
  simp only [e1, hfT] at hP1
  have hv : cubeL2Sq n p v ≤ w / 4 := by
    have hvv : cubeL2Sq n p v = cubeL2Sq n p (fun x => Ghi x - harmonicExtension g (ind x)) := by
      unfold cubeL2Sq
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [v]
      ring
    rw [hvv]
    calc cubeL2Sq n p (fun x => Ghi x - harmonicExtension g (ind x))
        ≤ 32 * ((J.card : ℝ) ^ 2 * 2 ^ J.card / (p * (1 - p) * n)) * cubeL2Sq n p Ghi := hP1
      _ ≤ (1 / 4) * w := by rw [hmassGhi]; exact mul_le_mul_of_nonneg_right hε hw0
      _ = w / 4 := by ring
  have heq : (fun x => harmonicExtension u (ind x)) = fun x => a x + v x := by
    funext x; exact hsum x
  have := cubeL2Sq_add_ge hp_pos.le hp_lt_one.le a v
  show w / 4 ≤ cubeL2Sq n p (fun x => harmonicExtension u (ind x))
  rw [heq]
  linarith

lemma tail_lower_of_cube {k M : ℕ} {p : ℝ}
    (hr : 0 < r) (hrn : r < n) (hp : p = r / n) (hp_pos : 0 < p) (hp_half : p ≤ 1 / 2)
    (J : Finset (Fin n)) (hJ : J.card ≤ M)
    (hMr : M ≤ r) (hMnr : M ≤ n - r) (hkr : k ≤ r) (hknr : k ≤ n - r)
    (hn1 : (n : ℝ) ≥ 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)))
    (G : (Fin n → Bool) → ℝ) (hGdep : ∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → G x = G y)
    (h : Slice n r → ℝ) (hh : h = sliceOfCube G) :
    (∑ A ∈ J.powerset.filter (fun A => k < A.card),
        (Boolean.MultilinearPoly.cubeFourierCoeff n p G A) ^ 2) / 8 ≤ sliceNormSq (highPart k h) := by
  classical
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have hp1p : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  have hn_pos : 0 < n := lt_of_lt_of_le hr hrn.le
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  set ω := Boolean.MultilinearPoly.cubeCharacter n p with hω
  set ĝ := Boolean.MultilinearPoly.cubeFourierCoeff n p G with hĝ
  set s_hi := J.powerset.filter (fun A => k < A.card) with hs_hi
  set s_lo := J.powerset.filter (fun A => ¬ k < A.card) with hs_lo
  set w := ∑ A ∈ s_hi, (ĝ A) ^ 2 with hw
  let Ghi : (Fin n → Bool) → ℝ := fun x => ∑ A ∈ s_hi, ĝ A * ω A x
  let Glo : (Fin n → Bool) → ℝ := fun x => ∑ A ∈ s_lo, ĝ A * ω A x
  have hG : ∀ x, G x = Glo x + Ghi x := by
    intro x
    rw [Invariance.FKMW.MultilinearPoly.cubeFourierInversion_powerset_of_dependsOnCoords hp_pos hp_lt_one J G
      hGdep x]
    simp only [Glo, Ghi, hs_hi, hs_lo]
    rw [add_comm, Finset.sum_filter_add_sum_filter_not]
  have hh' : h = fun T => sliceOfCube (r := r) Glo T + sliceOfCube (r := r) Ghi T := by
    rw [hh]; funext T; simp only [sliceOfCube]; exact hG _
  have hdegLo : HasDegreeAtMost k (sliceOfCube (r := r) Glo) := by
    refine hasDegreeAtMost_sliceOfCube_sum hr hrn p hp s_lo ĝ k ?_
    intro A hA
    simp only [hs_lo, Finset.mem_filter] at hA
    omega
  have hdegHi : HasDegreeAtMost M (sliceOfCube (r := r) Ghi) := by
    refine hasDegreeAtMost_sliceOfCube_sum hr hrn p hp s_hi ĝ M ?_
    intro A hA
    simp only [hs_hi, Finset.mem_filter, Finset.mem_powerset] at hA
    exact le_trans (Finset.card_le_card hA.1) hJ
  set g := sliceOfCube (r := r) Ghi with hg
  have hhigh : highPart k h = highPart k g := by
    rw [hh', highPart_add hr hrn, highPart_eq_zero_of_degree_le hr hrn k _ hdegLo]
    funext S; simp
  set u := highPart k g with hu
  have hdeg_u : ∀ s : ℕ, M < s → degreeProj (m := n) (k := r) s u = 0 := by
    intro s hs
    by_cases hsk : s ≤ k
    · exact degreeProj_highPart_of_le hr hrn k g s hsk
    · rw [hu, degreeProj_highPart_of_gt hr hrn k g s (Nat.lt_of_not_le hsk)]
      exact hdegHi s hs
  -- numerics
  have hn_ge : (M : ℝ) ^ 2 * 2 ^ M * 128 ≤ n * (p * (1 - p)) := by
    have := hn1
    rw [ge_iff_le, div_le_iff₀ hp1p] at this
    linarith
  have hd_u : M ≤ harmonicExtensionDegree u := by
    unfold harmonicExtensionDegree
    exact le_min hMr hMnr
  have hMsq : (M : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * 2 ^ M := by
    have : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
    nlinarith [sq_nonneg (M : ℝ)]
  have hn_large_M : (n : ℝ) ≥ (M : ℝ) ^ 2 / (p * (1 - p)) := by
    rw [ge_iff_le, div_le_iff₀ hp1p]; nlinarith
  have hl2 := Invariance.FKMW.l2_invariance_plike u M hd_u hdeg_u p hp hp_pos hp_half (by
    exact_mod_cast hn_large_M)
  simp only at hl2
  have hdbound : (J.card : ℝ) ^ 2 * 2 ^ J.card ≤ (M : ℝ) ^ 2 * 2 ^ M := by
    have h1 : (J.card : ℝ) ≤ M := by exact_mod_cast hJ
    have h2 : (2 : ℝ) ^ J.card ≤ 2 ^ M := pow_le_pow_right₀ (by norm_num) hJ
    calc (J.card : ℝ) ^ 2 * 2 ^ J.card ≤ (M : ℝ) ^ 2 * 2 ^ J.card :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h1 2) (by positivity)
      _ ≤ (M : ℝ) ^ 2 * 2 ^ M := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hn_large_d : (n : ℝ) ≥ (J.card : ℝ) ^ 2 * (2 : ℝ) ^ J.card / (p * (1 - p)) := by
    rw [ge_iff_le, div_le_iff₀ hp1p]; nlinarith
  have hε : (32 : ℝ) * ((J.card : ℝ) ^ 2 * 2 ^ J.card / (p * (1 - p) * n)) ≤ 1 / 4 := by
    have h1 : (J.card : ℝ) ^ 2 * 2 ^ J.card / (p * (1 - p) * n) ≤ 1 / 128 := by
      rw [div_le_iff₀ (mul_pos hp1p hn_posR)]; nlinarith
    linarith
  have hs : ∀ A ∈ s_hi, A ⊆ J ∧ k < A.card := by
    intro A hA
    simp only [hs_hi, Finset.mem_filter, Finset.mem_powerset] at hA
    exact hA
  have hcube := highPart_cube_mass (r := r) (k := k) hr hrn hp hp_pos hp_half J
    (le_trans hJ hMr) (le_trans hJ hMnr) hkr hknr hn_large_d hε s_hi hs ĝ
  have hδ : 4 * ((M : ℝ) ^ 2 / (p * (1 - p) * n)) ≤ 1 / 32 := by
    have h1 : (M : ℝ) ^ 2 / (p * (1 - p) * n) ≤ 1 / 128 := by
      rw [div_le_iff₀ (mul_pos hp1p hn_posR)]; nlinarith
    linarith
  have havg0 : 0 ≤ avg (fun S : Slice n r => u S ^ 2) := by
    unfold avg
    exact div_nonneg (Finset.sum_nonneg fun S _ => sq_nonneg _) (Nat.cast_nonneg _)
  have hcube2 : cubeL2Sq n p (fun x => harmonicExtension u fun i => if x i = true then 1 else 0) ≤
      2 * avg (fun S : Slice n r => u S ^ 2) := by
    have h1 := (abs_le.mp hl2).1
    nlinarith
  rw [hhigh]
  show w / 8 ≤ avg (fun S : Slice n r => u S ^ 2)
  have : w / 4 ≤ cubeL2Sq n p (fun x => harmonicExtension u fun i => if x i = true then 1 else 0) :=
    hcube
  linarith

end Reduction

section Final

/-! #### Reduction of a junta to its canonical `m`-cube -/

section Junta

variable {n m : ℕ}

lemma cubeCharacter_comp_embedding (p : ℝ) (e : Fin m ↪ Fin n) (B : Finset (Fin m))
    (x : Fin n → Bool) :
    Boolean.MultilinearPoly.cubeCharacter m p B (fun j => x (e j)) =
      Boolean.MultilinearPoly.cubeCharacter n p (B.map e) x := by
  unfold Boolean.MultilinearPoly.cubeCharacter
  rw [Finset.prod_map]

/-- Fourier coefficients of a function of `x ∘ e` are those of the function itself, transported
along `e`. -/
lemma cubeFourierCoeff_map_embedding (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (e : Fin m ↪ Fin n) (Hf : (Fin m → Bool) → ℝ) (G : (Fin n → Bool) → ℝ)
    (hG : ∀ x, G x = Hf (fun j => x (e j))) (B : Finset (Fin m)) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p G (B.map e) =
      Boolean.MultilinearPoly.cubeFourierCoeff m p Hf B := by
  classical
  let ι : Finset (Fin m) ↪ Finset (Fin n) :=
    ⟨fun B => B.map e, fun B B' h => Finset.map_injective e h⟩
  let Hh := Boolean.MultilinearPoly.cubeFourierCoeff m p Hf
  let c : Finset (Fin n) → ℝ := fun A =>
    if h : ∃ B, ι B = A then Hh (Classical.choose h) else 0
  have hc : ∀ B, c (ι B) = Hh B := by
    intro B
    have h : ∃ B', ι B' = ι B := ⟨B, rfl⟩
    simp only [c, h, ↓reduceDIte]
    congr 1
    exact ι.injective (Classical.choose_spec h)
  have hGexp : G = fun x => ∑ A ∈ (Finset.univ : Finset (Finset (Fin m))).map ι,
      c A * Boolean.MultilinearPoly.cubeCharacter n p A x := by
    funext x
    rw [Finset.sum_map, hG x, Boolean.cubeFourierInversion m p hp_pos hp_lt_one Hf]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [hc B, cubeCharacter_comp_embedding]
    rfl
  have := Boolean.MultilinearPoly.cubeFourierCoeff_sum_cubeCharacter n p hp_pos hp_lt_one
    ((Finset.univ : Finset (Finset (Fin m))).map ι) c (B.map e)
  rw [hGexp]
  have hmem : B.map e ∈ (Finset.univ : Finset (Finset (Fin m))).map ι := by
    rw [Finset.mem_map]; exact ⟨B, Finset.mem_univ _, rfl⟩
  rw [this]
  simp only [hmem, ↓reduceIte]
  exact hc B

end Junta

/-- The `μ_p`-Fourier mass above level `k` of the `±1` function on the cube `{0,1}^m` that is `1`
where `Hb` is true and `-1` elsewhere. -/
def juntaMass (p : ℝ) (k m : ℕ) (Hb : (Fin m → Bool) → Bool) : ℝ :=
  ∑ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card),
    (Boolean.MultilinearPoly.cubeFourierCoeff m p (fun y => if Hb y then 1 else -1) B) ^ 2

/-- **Finite-family uniformity (cube side).** A `±1`-valued cube function that depends on at most
`M` coordinates and has some nonzero Fourier coefficient above level `k` has high-level `μ_p`-mass
at least `w₀(p,k,M) > 0`: after relabelling the relevant coordinates `J ≃ Fin m` (`m ≤ M`) it is
one of finitely many Boolean functions on the canonical `m`-cube. -/
theorem cube_junta_highMass_lower_bound (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (k M : ℕ) :
    ∃ w₀ : ℝ, 0 < w₀ ∧ ∀ (n : ℕ) (J : Finset (Fin n)), J.card ≤ M →
      ∀ G : (Fin n → Bool) → ℝ, (∀ x, G x = 1 ∨ G x = -1) →
      (∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → G x = G y) →
      (∃ A : Finset (Fin n), k < A.card ∧ Boolean.MultilinearPoly.cubeFourierCoeff n p G A ≠ 0) →
      w₀ ≤ ∑ A ∈ J.powerset.filter (fun A => k < A.card),
        (Boolean.MultilinearPoly.cubeFourierCoeff n p G A) ^ 2 := by
  classical
  let Fam := Σ m : Fin (M + 1), (Fin m.1 → Bool) → Bool
  let mass : Fam → ℝ := fun q => juntaMass p k q.1.1 q.2
  let P : Finset Fam := (Finset.univ : Finset Fam).filter (fun q => 0 < mass q)
  refine ⟨if h : P.Nonempty then P.inf' h mass else 1, ?_, ?_⟩
  · split_ifs with h
    · exact (Finset.lt_inf'_iff h).mpr (fun q hq => (Finset.mem_filter.mp hq).2)
    · exact one_pos
  · intro n J hJ G hGb hGdep hex
    set m := J.card with hm
    let e : Fin m ↪o Fin n := J.orderEmbOfFin rfl
    let e' : Fin m ↪ Fin n := e.toEmbedding
    have hrange : ∀ i ∈ J, ∃ j : Fin m, e' j = i := by
      intro i hi
      have : i ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hi
      exact this
    have hmemJ : ∀ j : Fin m, e' j ∈ J := fun j => Finset.orderEmbOfFin_mem J rfl j
    let Hb : (Fin m → Bool) → Bool := fun y =>
      decide (G (Function.extend e' y (fun _ => false)) = 1)
    let Hf : (Fin m → Bool) → ℝ := fun y => if Hb y then 1 else -1
    have hGeq : ∀ x, G x = Hf (fun j => x (e' j)) := by
      intro x
      have h1 : G x = G (Function.extend e' (fun j => x (e' j)) (fun _ => false)) := by
        apply hGdep
        intro i hi
        obtain ⟨j, rfl⟩ := hrange i hi
        rw [e'.injective.extend_apply]
      rw [h1]
      simp only [Hf, Hb, decide_eq_true_eq]
      rcases hGb (Function.extend e' (fun j => x (e' j)) (fun _ => false)) with h | h
      · simp [h]
      · have : ¬ ((-1 : ℝ) = 1) := by norm_num
        simp [h, this]
    have hcoeff : ∀ B : Finset (Fin m), Boolean.MultilinearPoly.cubeFourierCoeff n p G (B.map e') =
        Boolean.MultilinearPoly.cubeFourierCoeff m p Hf B :=
      cubeFourierCoeff_map_embedding p hp_pos hp_lt_one e' Hf G hGeq
    let q : Fam := ⟨⟨m, Nat.lt_succ_of_le hJ⟩, Hb⟩
    have hmass_le : mass q ≤ ∑ A ∈ J.powerset.filter (fun A => k < A.card),
        (Boolean.MultilinearPoly.cubeFourierCoeff n p G A) ^ 2 := by
      show juntaMass p k m Hb ≤ _
      unfold juntaMass
      have hinj : Function.Injective (fun B : Finset (Fin m) => B.map e') :=
        fun B B' h => Finset.map_injective e' h
      calc ∑ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card),
            (Boolean.MultilinearPoly.cubeFourierCoeff m p (fun y => if Hb y then 1 else -1) B) ^ 2
          = ∑ B ∈ (Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card),
            (Boolean.MultilinearPoly.cubeFourierCoeff n p G (B.map e')) ^ 2 := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [hcoeff B]
        _ = ∑ A ∈ ((Finset.univ : Finset (Finset (Fin m))).filter (fun B => k < B.card)).image
              (fun B => B.map e'), (Boolean.MultilinearPoly.cubeFourierCoeff n p G A) ^ 2 := by
            rw [Finset.sum_image (fun B _ B' _ h => hinj h)]
        _ ≤ _ := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
            intro A hA
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
            simp only [Finset.mem_filter, Finset.mem_powerset, Finset.card_map]
            refine ⟨?_, hB⟩
            intro a ha
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp ha
            exact hmemJ j
    -- positivity of the canonical mass
    obtain ⟨A, hAk, hA0⟩ := hex
    have hAJ : A ⊆ J := by
      by_contra hnot
      exact hA0 (Invariance.FKMW.MultilinearPoly.cubeFourierCoeff_eq_zero_of_dependsOnCoords J G hGdep A hnot
        hp_pos hp_lt_one)
    let B₀ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter (fun j => e' j ∈ A)
    have hB₀ : B₀.map e' = A := by
      ext a
      simp only [Finset.mem_map, B₀, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · intro ha
        obtain ⟨j, rfl⟩ := hrange a (hAJ ha)
        exact ⟨j, ha, rfl⟩
    have hB₀card : k < B₀.card := by
      have : (B₀.map e').card = B₀.card := Finset.card_map _
      rw [hB₀] at this; omega
    have hpos : 0 < mass q := by
      show 0 < juntaMass p k m Hb
      unfold juntaMass
      have hterm : 0 < (Boolean.MultilinearPoly.cubeFourierCoeff m p Hf B₀) ^ 2 := by
        have : Boolean.MultilinearPoly.cubeFourierCoeff m p Hf B₀ ≠ 0 := by
          rw [← hcoeff B₀, hB₀]; exact hA0
        positivity
      refine lt_of_lt_of_le hterm ?_
      exact Finset.single_le_sum (f := fun B => (Boolean.MultilinearPoly.cubeFourierCoeff m p
        (fun y => if Hb y then 1 else -1) B) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₀card⟩)
    have hqP : q ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
    have hne : P.Nonempty := ⟨q, hqP⟩
    simp only [hne, ↓reduceDIte]
    exact le_trans (Finset.inf'_le mass hqP) hmass_le

end Final

section Final2

variable {n r : ℕ}

/-- A slice function depending only on `S ∩ J` is the restriction of a cube function depending
only on the coordinates in `J`, with values in the same set. -/
lemma exists_cube_of_dependsOnInter (J : Finset (Fin n)) (h : Slice n r → ℝ)
    (hh : IsPlusMinusOne h) (hd : DependsOnInter J h) :
    ∃ G : (Fin n → Bool) → ℝ, (∀ x, G x = 1 ∨ G x = -1) ∧
      (∀ x y : Fin n → Bool, (∀ i ∈ J, x i = y i) → G x = G y) ∧ h = sliceOfCube G := by
  classical
  let Hf : Finset (Fin n) → ℝ := fun T =>
    if hex : ∃ S : Slice n r, S.1 ∩ J = T then h (Classical.choose hex) else 1
  refine ⟨fun b => Hf (J.filter fun i => b i = true), ?_, ?_, ?_⟩
  · intro x
    simp only [Hf]
    split_ifs with hex
    · exact hh _
    · exact Or.inl rfl
  · intro x y hxy
    have : (J.filter fun i => x i = true) = J.filter fun i => y i = true := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hx⟩; exact ⟨hi, by rw [← hxy i hi]; exact hx⟩
      · rintro ⟨hi, hy⟩; exact ⟨hi, by rw [hxy i hi]; exact hy⟩
    simp only [this]
  · funext S
    simp only [sliceOfCube]
    have hT : (J.filter fun i => decide (i ∈ S.1) = true) = S.1 ∩ J := by
      ext i; simp [Finset.mem_inter, and_comm]
    simp only [hT, Hf]
    have hex : ∃ S' : Slice n r, S'.1 ∩ J = S.1 ∩ J := ⟨S, rfl⟩
    simp only [hex, dite_true]
    exact (hd _ _ (Classical.choose_spec hex)).symm

/-- **Tail lower bound for juntas.** For `0 < p ≤ 1/2` and `k, M` there are `N` and `c > 0` such
that for every slice of density `p = r/n` with `n ≥ N`: a `±1`-valued `h` that depends only on
`S ∩ J` for some `|J| ≤ M`, and does not have degree at most `k`, satisfies `c ≤ ‖h^{>k}‖²`.
`N` and `c` depend only on `p`, `k` and `M`. -/
theorem degree_gt_k_tail_lower_bound (p : ℝ) (hp_pos : 0 < p) (hp_half : p ≤ 1 / 2) (k M : ℕ) :
    ∃ N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ {n r : ℕ}, N ≤ n → r ≤ n → p = (r : ℝ) / n →
      ∀ (J : Finset (Fin n)), J.card ≤ M → ∀ h : Slice n r → ℝ, IsPlusMinusOne h →
      DependsOnInter J h → ¬ HasDegreeAtMost k h → c ≤ sliceNormSq (highPart k h) := by
  classical
  have hp_lt_one : p < 1 := lt_of_le_of_lt hp_half (by norm_num)
  have hp1p : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  obtain ⟨w₀, hw₀, hcube⟩ := cube_junta_highMass_lower_bound p hp_pos hp_lt_one k M
  set B : ℝ := 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) + ((M : ℝ) + k + 2) / p +
    2 * ((M : ℝ) + k) + 2 with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨⌈B⌉₊, w₀ / 8, by positivity, ?_⟩
  intro n r hNn hrn hp J hJ h hpm hdep hnot
  have hnB : B ≤ n := le_trans (Nat.le_ceil B) (by exact_mod_cast hNn)
  have hn_posR : (0 : ℝ) < n := by
    have : (0 : ℝ) < B := by
      have : (0 : ℝ) < 2 := by norm_num
      positivity
    linarith
  have hn_pos : 0 < n := by exact_mod_cast hn_posR
  have hr_eq : (r : ℝ) = p * n := by rw [hp]; field_simp
  have h1 : 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) ≤ n := by
    have : 0 ≤ ((M : ℝ) + k + 2) / p := by positivity
    have : 0 ≤ 2 * ((M : ℝ) + k) := by positivity
    linarith
  have h2 : ((M : ℝ) + k + 2) / p ≤ n := by
    have : 0 ≤ 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) := by positivity
    have : 0 ≤ 2 * ((M : ℝ) + k) := by positivity
    linarith
  have h3 : 2 * ((M : ℝ) + k) + 2 ≤ n := by
    have : 0 ≤ 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) := by positivity
    have : 0 ≤ ((M : ℝ) + k + 2) / p := by positivity
    linarith
  have h2' : (M : ℝ) + k + 2 ≤ p * n := by
    rw [div_le_iff₀ hp_pos] at h2; linarith
  have hr_ge : (M : ℝ) + k + 2 ≤ r := by rw [hr_eq]; exact h2'
  have hr_le : (r : ℝ) ≤ n / 2 := by rw [hr_eq]; nlinarith
  have hMr : M ≤ r := by
    have : (M : ℝ) ≤ r := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hkr : k ≤ r := by
    have : (k : ℝ) ≤ r := by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact_mod_cast this
  have hr_pos : 0 < r := by
    have : (0 : ℝ) < r := by
      linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M), (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hrn' : r < n := by
    have : (r : ℝ) < n := by linarith
    exact_mod_cast this
  have hnr : ((n - r : ℕ) : ℝ) = n - r := Nat.cast_sub hrn
  have hMnr : M ≤ n - r := by
    have : (M : ℝ) ≤ ((n - r : ℕ) : ℝ) := by rw [hnr]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    exact_mod_cast this
  have hknr : k ≤ n - r := by
    have : (k : ℝ) ≤ ((n - r : ℕ) : ℝ) := by rw [hnr]; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    exact_mod_cast this
  obtain ⟨G, hGb, hGdep, hhG⟩ := exists_cube_of_dependsOnInter J h hpm hdep
  -- a nonzero high coefficient exists
  have hex : ∃ A : Finset (Fin n), k < A.card ∧ Boolean.MultilinearPoly.cubeFourierCoeff n p G A ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hnot
    have hexp : ∀ x, G x = ∑ A ∈ J.powerset.filter (fun A => ¬ k < A.card),
        Boolean.MultilinearPoly.cubeFourierCoeff n p G A * Boolean.MultilinearPoly.cubeCharacter n p A x := by
      intro x
      rw [Invariance.FKMW.MultilinearPoly.cubeFourierInversion_powerset_of_dependsOnCoords hp_pos hp_lt_one J G
        hGdep x, ← Finset.sum_filter_add_sum_filter_not J.powerset (fun A => k < A.card)]
      have : ∑ A ∈ J.powerset.filter (fun A => k < A.card),
          Boolean.MultilinearPoly.cubeFourierCoeff n p G A * Boolean.MultilinearPoly.cubeCharacter n p A x = 0 :=
        Finset.sum_eq_zero fun A hA => by
          rw [hcon A (Finset.mem_filter.mp hA).2]; simp
      rw [this, zero_add]
    have : h = sliceOfCube (r := r) (fun x => ∑ A ∈ J.powerset.filter (fun A => ¬ k < A.card),
        Boolean.MultilinearPoly.cubeFourierCoeff n p G A * Boolean.MultilinearPoly.cubeCharacter n p A x) := by
      rw [hhG]; funext T; simp only [sliceOfCube]; exact hexp _
    rw [this]
    refine hasDegreeAtMost_sliceOfCube_sum hr_pos hrn' p hp _ _ k ?_
    intro A hA
    have := (Finset.mem_filter.mp hA).2
    omega
  have hw := hcube n J hJ G hGb hGdep hex
  have hn1 : (n : ℝ) ≥ 128 * ((M : ℝ) ^ 2 * 2 ^ M) / (p * (1 - p)) := h1
  have := tail_lower_of_cube (r := r) hr_pos hrn' hp hp_pos hp_half J hJ hMr hMnr hkr hknr hn1 G
    hGdep h hhG
  linarith

end Final2

end

end Applications

end

end Invariance.FKMW
