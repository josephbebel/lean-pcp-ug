import Invariance.FKMW.Applications.JuntaLemma
import Invariance.FKMW.Noise.Damping
import Invariance.FKMW.Influence.Poincare
import Invariance.FKMW.Applications.FourthMoment.Main

/-!
# Dichotomy for pairwise influences (Lemma 8.2 and Corollary 8.4)

Lemma 8.2 and Corollary 8.4 of Filmus–Kindler–Mossel–Wimmer. Notation:
`P_{ij}[f] = pairwiseSliceInfluence f i j = ‖f - f∘(ij)‖²` (the paper's normalization
`Inf^s_{ij}[f] = E[(f - f^{(ij)})²]`). With `ε = ‖f^{>k}‖²` and `K = K(p₀, k)` the constant of the
low-degree fourth-moment bound `FourthMoment.slice_fourth_moment_uniform` (used in place of Lee–Yau
hypercontractivity: by Hölder, `‖D^{≤k}‖² ≤ ‖D^{≤k}‖₄ ‖D‖_{4/3} ≤ K^{1/4} ‖D^{≤k}‖₂ ‖D‖_{4/3}` for
`D = f - f∘(ij)`, see `pair_low_sq_le`), a `±1`-valued `f` satisfies, for every pair `i, j`,
`P_{ij}[f] ≤ 8 ε` or `P_{ij}[f] ≥ 1/K` (`pairwise_dichotomy_uniform`, `pairwise_dichotomy`).
Consequently a `±1` function of degree at most `k` is a junta on a number of coordinates
depending only on `p` and `k` (`degree_junta`, Corollary 8.4).

(The paper states the dichotomy with thresholds `ε/2` and a constant `J_{p,k}`, working with
`g = (f - f^{(ij)})/2`; the constants here differ, and only their existence is used in the
applications.)
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice Probability

open scoped BigOperators
open Invariance.FKMW

noncomputable section

section Spectral

variable {n r : ℕ}

/-- `‖h‖²` in the `l2NormSq` normalization equals `sliceNormSq`. -/
lemma l2NormSq_eq_sliceNormSq (h : Slice n r → ℝ) : l2NormSq (n := n) (m := r) h = sliceNormSq h := by
  unfold l2NormSq l2Inner sliceNormSq
  congr 1
  funext S
  ring

lemma sliceNormSq_nonneg (h : Slice n r → ℝ) : 0 ≤ sliceNormSq h :=
  avg_nonneg' fun S => sq_nonneg _

lemma l2NormSq_nonneg_app (h : Slice n r → ℝ) : 0 ≤ l2NormSq (n := n) (m := r) h := by
  rw [l2NormSq_eq_sliceNormSq]; exact sliceNormSq_nonneg h

/-- `‖h∘σ‖² = ‖h‖²`. -/
lemma sliceNormSq_comp_perm (σ : Equiv.Perm (Fin n)) (h : Slice n r → ℝ) :
    sliceNormSq (fun S => h (σ • S)) = sliceNormSq h :=
  avg_smul_perm' σ (fun S => h S ^ 2)

/-- `‖h - h∘σ‖² ≤ 4‖h‖²`. -/
lemma permDiff_le_four_mul (h : Slice n r → ℝ) (σ : Equiv.Perm (Fin n)) :
    permDiff h σ ≤ 4 * sliceNormSq h := by
  have h1 : permDiff h σ ≤ avg (fun S : Slice n r => 2 * h S ^ 2 + 2 * h (σ • S) ^ 2) :=
    avg_le_avg' fun S => by nlinarith [sq_nonneg (h S + h (σ • S))]
  rw [avg_add', avg_const_mul', avg_const_mul', avg_smul_perm' σ (fun S => h S ^ 2)] at h1
  unfold sliceNormSq
  linarith

lemma permDiff_nonneg (h : Slice n r → ℝ) (σ : Equiv.Perm (Fin n)) : 0 ≤ permDiff h σ :=
  avg_nonneg' fun S => sq_nonneg _


lemma rpow_four_thirds_le (x : ℝ) (hx : x = 0 ∨ x = 2 ∨ x = -2) : |x| ^ ((4 : ℝ) / 3) ≤ x ^ 2 := by
  rcases hx with rfl | rfl | rfl
  · simp
  · have h : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa [abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using h.trans (by norm_num)
  · have h : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ ((2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa [abs_neg, abs_of_pos (show (0 : ℝ) < 2 by norm_num)] using h.trans (by norm_num)

lemma diff_values {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a - b = 0 ∨ a - b = 2 ∨ a - b = -2 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- The arithmetic of the dichotomy: if `Q⁴ = P³` and `t (P - 4ε) ≤ A ≤ Q²` (with `ε, P, Q ≥ 0`,
`t > 0`), then `P ≤ 8ε` or `P ≥ t²/4`. -/
lemma dichotomy_arith {P ε t A Q : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hQ4 : Q ^ 4 = P ^ 3) (hlow : t * (P - 4 * ε) ≤ A) (hA : A ≤ Q ^ 2) :
    P ≤ 8 * ε ∨ t ^ 2 / 4 ≤ P := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  have hPpos : 0 < P := by linarith
  have h3 : t * (P / 2) < Q ^ 2 := by nlinarith
  have h4 : (t * (P / 2)) ^ 2 < (Q ^ 2) ^ 2 :=
    pow_lt_pow_left₀ h3 (by positivity) (by norm_num)
  have h5 : (Q ^ 2) ^ 2 = P ^ 3 := by rw [← hQ4]; ring
  rw [h5] at h4
  have h6 : t ^ 2 / 4 * P ^ 2 < P ^ 2 * P := by nlinarith
  have h7 : t ^ 2 / 4 < P := by
    by_contra h
    push Not at h
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg P)]
  linarith

variable (hr : 0 < r) (hrn : r < n)

include hr hrn in
/-- Completeness: `f = dampOp 1 f`. -/
lemma dampOp_one (f : Slice n r → ℝ) : dampOp (fun _ => (1 : ℝ)) f = f := by
  have := nonempty_slice hr hrn
  have h := degreeProj_sum_eq hr hrn f
  funext S
  have := congrFun h S
  simpa [dampOp] using this

include hr hrn in
lemma lowPart_eq_dampOp (k : ℕ) (f : Slice n r → ℝ) :
    lowPart k f = dampOp (fun s => if s ≤ k then (1 : ℝ) else 0) f := by
  funext S
  unfold lowPart dampOp
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
    omega
  · intro s hs hs'
    simp only [Finset.mem_filter, Finset.mem_range, not_and, not_le] at hs hs'
    have hM : maxDeg n r < s := by
      by_contra hc
      have := hs' (by omega)
      omega
    exact congrFun (SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn s hM f) S

lemma dampOp_sub_coeff (c₁ c₂ : ℕ → ℝ) (f : Slice n r → ℝ) (S : Slice n r) :
    dampOp c₁ f S - dampOp c₂ f S = dampOp (fun s => c₁ s - c₂ s) f S := by
  unfold dampOp
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

include hr hrn in
lemma highPart_eq_dampOp (k : ℕ) (f : Slice n r → ℝ) :
    highPart k f = dampOp (fun s => if k < s then (1 : ℝ) else 0) f := by
  funext S
  unfold highPart
  have h1 : f S = dampOp (fun _ => (1 : ℝ)) f S := (congrFun (dampOp_one hr hrn f) S).symm
  rw [lowPart_eq_dampOp hr hrn, h1, dampOp_sub_coeff]
  unfold dampOp
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ≤ k
  · have : ¬ k < s := by omega
    simp [h, this]
  · have : k < s := by omega
    simp [h, this]

lemma permAct_eq_comp (σ : Equiv.Perm (Fin n)) (hσ : σ⁻¹ = σ) (f : Slice n r → ℝ) :
    permAct (m := n) (k := r) σ f = fun S => f (σ • S) := by
  funext S
  show f (permOnSlice σ⁻¹ S) = f (permOnSlice σ S)
  rw [hσ]

lemma permDiff_eq_l2NormSq (σ : Equiv.Perm (Fin n)) (f : Slice n r → ℝ) :
    permDiff f σ = l2NormSq (n := n) (m := r) (fun S => f S - f (σ • S)) := by
  rw [l2NormSq_eq_sliceNormSq]
  rfl

include hr hrn in
lemma permDiff_dampOp (σ : Equiv.Perm (Fin n)) (hσ : σ⁻¹ = σ) (c : ℕ → ℝ) (f : Slice n r → ℝ) :
    permDiff (dampOp c f) σ = ∑ s ∈ Finset.range (maxDeg n r + 1),
      c s ^ 2 * l2NormSq (n := n) (m := r) (degreeProj s (fun S => f S - f (σ • S))) := by
  have e1 : (fun S => dampOp c f S - dampOp c f (σ • S)) =
      dampOp c (fun S => f S - f (σ • S)) := by
    have h1 := dampOp_sub (n := n) (r := r) c f (permAct (m := n) (k := r) σ f)
    have h2 := dampOp_permAct (n := n) (r := r) c σ f
    rw [permAct_eq_comp σ hσ f] at h1
    rw [permAct_eq_comp σ hσ (dampOp c f), permAct_eq_comp σ hσ f] at h2
    rw [h1]
    funext S
    have := congrFun h2 S
    rw [← this]
  rw [permDiff_eq_l2NormSq, e1, l2NormSq_dampOp_eq hr hrn]

include hr hrn in
lemma permDiff_split (σ : Equiv.Perm (Fin n)) (hσ : σ⁻¹ = σ) (k : ℕ) (f : Slice n r → ℝ) :
    permDiff f σ = permDiff (lowPart k f) σ + permDiff (highPart k f) σ := by
  have h0 := permDiff_dampOp hr hrn σ hσ (fun _ => (1 : ℝ)) f
  rw [dampOp_one hr hrn f] at h0
  rw [lowPart_eq_dampOp hr hrn, highPart_eq_dampOp hr hrn, permDiff_dampOp hr hrn σ hσ,
    permDiff_dampOp hr hrn σ hσ, h0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases h : s ≤ k
  · have : ¬ k < s := by omega
    simp [h, this]
  · have : k < s := by omega
    simp [h, this]

include hr hrn in
lemma heat_lower (σ : Equiv.Perm (Fin n)) (hσ : σ⁻¹ = σ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (k : ℕ) (f : Slice n r → ℝ) :
    ρ ^ (2 * k) * permDiff (lowPart k f) σ ≤
      sliceNormSq (_root_.Slice.Fourier.heatOp ρ (fun S => f S - f (σ • S))) := by
  rw [← l2NormSq_eq_sliceNormSq, ← dampOp_heatOp, l2NormSq_dampOp_eq hr hrn,
    lowPart_eq_dampOp hr hrn, permDiff_dampOp hr hrn σ hσ, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  have hu := l2NormSq_nonneg_app (n := n) (r := r)
    (degreeProj s (fun S => f S - f (σ • S)))
  by_cases h : s ≤ k
  · have hle : ρ ^ (2 * k) ≤ (ρ ^ s) ^ 2 := by
      rw [← pow_mul, mul_comm]
      exact pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    rw [if_pos h, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_right hle hu
  · rw [if_neg h]
    have h0 : ρ ^ (2 * k) * ((0 : ℝ) ^ 2 * l2NormSq (n := n) (m := r)
        (degreeProj s (fun S => f S - f (σ • S)))) = 0 := by ring
    rw [h0]
    exact mul_nonneg (sq_nonneg _) hu

end Spectral

section Dual

open Slice.Fourier

variable {n r : ℕ}

/-- Weighted Pythagoras for two families that are cross-orthogonal. -/
lemma sum_mul_orth2 {X : Type*} [Fintype X] (u v : ℕ → X → ℝ) (a b : ℕ → ℝ) (E : Finset ℕ)
    (h : ∀ d ∈ E, ∀ e ∈ E, d ≠ e → ∑ x, u d x * v e x = 0) :
    ∑ x, (∑ d ∈ E, a d * u d x) * (∑ e ∈ E, b e * v e x) =
      ∑ d ∈ E, a d * b d * ∑ x, u d x * v d x := by
  classical
  have h1 : ∀ x, (∑ d ∈ E, a d * u d x) * (∑ e ∈ E, b e * v e x) =
      ∑ d ∈ E, ∑ e ∈ E, (a d * b e) * (u d x * v e x) := by
    intro x
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => by ring
  simp_rw [h1]
  calc ∑ x, ∑ d ∈ E, ∑ e ∈ E, (a d * b e) * (u d x * v e x)
      = ∑ d ∈ E, ∑ x, ∑ e ∈ E, (a d * b e) * (u d x * v e x) := Finset.sum_comm
    _ = ∑ d ∈ E, ∑ e ∈ E, ∑ x, (a d * b e) * (u d x * v e x) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ d ∈ E, a d * b d * ∑ x, u d x * v d x := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.sum_eq_single_of_mem d hd]
        · rw [Finset.mul_sum]
        · intro e he hne
          have := h d hd e he (Ne.symm hne)
          calc ∑ x, (a d * b e) * (u d x * v e x) = (a d * b e) * ∑ x, u d x * v e x := by
                rw [Finset.mul_sum]
            _ = 0 := by rw [this, mul_zero]

lemma cross_orth (hr : 0 < r) (hrn : r < n) (f g : Slice n r → ℝ) :
    ∀ d ∈ Finset.range (maxDeg n r + 1), ∀ e ∈ Finset.range (maxDeg n r + 1), d ≠ e →
      ∑ S : Slice n r, degreeProj d f S * degreeProj e g S = 0 := by
  classical
  have := nonempty_slice hr hrn
  intro d hd e he hde
  have h := l2Inner_degreeProj_orthog hr hrn d e hde (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 he)) f g
  have hc : (Fintype.card (Slice n r) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Fintype.card_pos)
  unfold l2Inner avg at h
  exact (div_eq_zero_iff.1 h).resolve_right hc

/-- `dampOp c` is self-adjoint for `l2Inner`. -/
lemma l2Inner_dampOp_symm (hr : 0 < r) (hrn : r < n) (c : ℕ → ℝ) (f g : Slice n r → ℝ) :
    l2Inner (n := n) (m := r) (dampOp c f) g = l2Inner (n := n) (m := r) f (dampOp c g) := by
  classical
  have := nonempty_slice hr hrn
  have hf := degreeProj_sum_eq hr hrn f
  have hg := degreeProj_sum_eq hr hrn g
  have hf' : ∀ S, f S = ∑ d ∈ Finset.range (maxDeg n r + 1), (1 : ℝ) * degreeProj d f S := by
    intro S; simpa using (congrFun hf S).symm
  have hg' : ∀ S, g S = ∑ d ∈ Finset.range (maxDeg n r + 1), (1 : ℝ) * degreeProj d g S := by
    intro S; simpa using (congrFun hg S).symm
  have e1 : ∑ S, dampOp c f S * g S = ∑ d ∈ Finset.range (maxDeg n r + 1),
      c d * 1 * ∑ S, degreeProj d f S * degreeProj d g S := by
    rw [← sum_mul_orth2 (fun d S => degreeProj d f S) (fun d S => degreeProj d g S) c (fun _ => 1)
      _ (cross_orth hr hrn f g)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← hg' S]; rfl
  have e2 : ∑ S, f S * dampOp c g S = ∑ d ∈ Finset.range (maxDeg n r + 1),
      1 * c d * ∑ S, degreeProj d f S * degreeProj d g S := by
    rw [← sum_mul_orth2 (fun d S => degreeProj d f S) (fun d S => degreeProj d g S) (fun _ => 1) c
      _ (cross_orth hr hrn f g)]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← hf' S]; rfl
  unfold l2Inner avg
  rw [e1, e2]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

lemma heatOp_symm (hr : 0 < r) (hrn : r < n) (ρ : ℝ) (f g : Slice n r → ℝ) :
    l2Inner (n := n) (m := r) (heatOp ρ f) g = l2Inner (n := n) (m := r) f (heatOp ρ g) :=
  l2Inner_dampOp_symm hr hrn (fun s => ρ ^ s) f g

/-- Composition of spectral dampings. -/
lemma dampOp_dampOp (hr : 0 < r) (hrn : r < n) (a b : ℕ → ℝ) (f : Slice n r → ℝ) :
    dampOp a (dampOp b f) = dampOp (fun s => a s * b s) f := by
  classical
  funext S
  show ∑ s ∈ Finset.range (maxDeg n r + 1), a s * degreeProj s (dampOp b f) S =
    ∑ s ∈ Finset.range (maxDeg n r + 1), (fun s => a s * b s) s * degreeProj s f S
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s ≤ maxDeg n r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
  have h := degreeProj_dampOp_of_le hr hrn b f s hs'
  have := congrFun h S
  rw [this]; ring

end Dual

section FMDichotomy

variable {n r : ℕ}

/-- Cauchy–Schwarz for uniform averages. -/
lemma avg_mul_sq_le_fm {α : Type*} [Fintype α] (f g : α → ℝ) :
    (avg (fun x => f x * g x)) ^ 2 ≤ avg (fun x => f x ^ 2) * avg (fun x => g x ^ 2) := by
  classical
  unfold avg
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  rw [div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- `⟨f^{≤k}, f⟩ = ‖f^{≤k}‖²`. -/
lemma lowPart_inner_self (hr : 0 < r) (hrn : r < n) (k : ℕ) (D : Slice n r → ℝ) :
    avg (fun S => lowPart k D S * D S) = avg (fun S => lowPart k D S ^ 2) := by
  set c : ℕ → ℝ := fun s => if s ≤ k then 1 else 0 with hc
  have hL : lowPart k D = dampOp c D := lowPart_eq_dampOp hr hrn k D
  have h1 : avg (fun S => lowPart k D S * D S) = l2Inner (dampOp c D) D := by rw [hL]; rfl
  have h2 : avg (fun S => lowPart k D S ^ 2) = l2Inner (dampOp c D) (dampOp c D) := by
    rw [hL]; unfold l2Inner; congr 1; funext S; ring
  rw [h1, h2, l2Inner_dampOp_symm hr hrn c D (dampOp c D), dampOp_dampOp hr hrn]
  have hcc : (fun s => c s * c s) = c := by
    funext s; simp only [hc]; split_ifs <;> norm_num
  rw [hcc]
  unfold l2Inner; congr 1; funext S; ring

/-- `P_{ij}[f^{≤k}] = ‖(f - f∘σ)^{≤k}‖²`. -/
lemma permDiff_lowPart_eq (hr : 0 < r) (hrn : r < n) (σ : Equiv.Perm (Fin n)) (hσ : σ⁻¹ = σ)
    (k : ℕ) (f : Slice n r → ℝ) :
    permDiff (lowPart k f) σ =
      avg (fun S => lowPart k (fun S => f S - f (σ • S)) S ^ 2) := by
  rw [lowPart_eq_dampOp hr hrn k f, permDiff_dampOp hr hrn σ hσ,
    lowPart_eq_dampOp hr hrn k (fun S => f S - f (σ • S))]
  have e : avg (fun S => dampOp (fun s => if s ≤ k then (1 : ℝ) else 0)
      (fun S => f S - f (σ • S)) S ^ 2) = l2NormSq (n := n) (m := r)
      (dampOp (fun s => if s ≤ k then (1 : ℝ) else 0) (fun S => f S - f (σ • S))) := by
    rw [l2NormSq_eq_sliceNormSq]; rfl
  rw [e, l2NormSq_dampOp_eq hr hrn]

lemma lowPart_hasDegreeAtMost_fm (hr : 0 < r) (hrn : r < n) (k : ℕ) (D : Slice n r → ℝ) :
    HasDegreeAtMost k (lowPart k D) := by
  intro s hs
  rw [lowPart_eq_dampOp hr hrn]
  by_cases hsm : s ≤ maxDeg n r
  · rw [degreeProj_dampOp_of_le hr hrn _ D s hsm]
    funext S
    have : ¬ s ≤ k := by omega
    simp [this]
  · exact SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn s (by omega) _

/-- **Level-`k` inequality for `{0, ±2}`-valued functions from the fourth-moment bound**:
`‖D^{≤k}‖⁴ ≤ K ‖D‖⁶ / 4` (Hölder `‖D^{≤k}‖² ≤ ‖D^{≤k}‖₄ ‖D‖_{4/3}` plus `E[u⁴] ≤ K E[u²]²`). -/
lemma pair_low_sq_le (hr : 0 < r) (hrn : r < n) {k : ℕ} {K : ℝ} (hK : 0 ≤ K)
    (hFM : ∀ u : Slice n r → ℝ, HasDegreeAtMost k u →
      avg (fun S => u S ^ 4) ≤ K * (avg (fun S => u S ^ 2)) ^ 2)
    (D : Slice n r → ℝ) (hD : ∀ S, D S = 0 ∨ D S = 2 ∨ D S = -2) :
    (avg (fun S => lowPart k D S ^ 2)) ^ 2 ≤ K * (avg (fun S => D S ^ 2)) ^ 3 / 4 := by
  classical
  set L : Slice n r → ℝ := lowPart k D with hLdef
  set X : ℝ := avg (fun S => L S ^ 2) with hXdef
  set I : Slice n r → ℝ := fun S => if D S = 0 then 0 else 1 with hIdef
  set μ : ℝ := avg I with hμ
  have hI2 : ∀ S, I S ^ 2 = I S := by intro S; simp only [hIdef]; split_ifs <;> norm_num
  have hI0 : ∀ S, 0 ≤ I S := by intro S; simp only [hIdef]; split_ifs <;> norm_num
  have hDI : ∀ S, D S ^ 2 = 4 * I S := by
    intro S; simp only [hIdef]
    rcases hD S with h | h | h <;> rw [h] <;> norm_num
  have hLD : ∀ S, L S * D S ≤ 2 * (|L S| * I S) := by
    intro S; simp only [hIdef]
    rcases hD S with h | h | h <;> rw [h]
    · simp
    · rw [if_neg (by norm_num)]; have := le_abs_self (L S); linarith
    · rw [if_neg (by norm_num)]; have := neg_abs_le (L S); linarith
  have avg_nn : ∀ g : Slice n r → ℝ, (∀ S, 0 ≤ g S) → 0 ≤ avg g := by
    intro g hg; unfold avg
    exact div_nonneg (Finset.sum_nonneg fun S _ => hg S) (Nat.cast_nonneg _)
  set a : ℝ := avg (fun S => |L S| * I S) with ha
  have ha0 : 0 ≤ a := avg_nn _ fun S => mul_nonneg (abs_nonneg _) (hI0 S)
  have hμ0 : 0 ≤ μ := avg_nn _ hI0
  have hX0 : 0 ≤ X := avg_nn _ fun S => sq_nonneg _
  have hXa : X ≤ 2 * a := by
    have e : X = avg (fun S => L S * D S) := (lowPart_inner_self hr hrn k D).symm
    rw [e, ha, ← avg_mul_left]
    exact avg_le_avg hLD
  set B : ℝ := avg (fun S => L S ^ 2 * I S) with hB
  have hB0 : 0 ≤ B := avg_nn _ fun S => mul_nonneg (sq_nonneg _) (hI0 S)
  have ha2 : a ^ 2 ≤ B * μ := by
    have h := avg_mul_sq_le_fm (fun S => |L S| * I S) I
    have e1 : (fun S => |L S| * I S * I S) = fun S => |L S| * I S := by
      funext S; rw [mul_assoc, ← sq, hI2]
    have e2 : (fun S => (|L S| * I S) ^ 2) = fun S => L S ^ 2 * I S := by
      funext S; rw [mul_pow, sq_abs, hI2]
    have e3 : (fun S => I S ^ 2) = I := by funext S; exact hI2 S
    rw [e1, e2, e3] at h
    exact h
  have hB2 : B ^ 2 ≤ avg (fun S => L S ^ 4) * μ := by
    have h := avg_mul_sq_le_fm (fun S => L S ^ 2) I
    have e2 : (fun S => (L S ^ 2) ^ 2) = fun S => L S ^ 4 := by funext S; ring
    have e3 : (fun S => I S ^ 2) = I := by funext S; exact hI2 S
    rw [e2, e3] at h
    exact h
  have h4 : avg (fun S => L S ^ 4) ≤ K * X ^ 2 := hFM L (lowPart_hasDegreeAtMost_fm hr hrn k D)
  have ha4 : a ^ 4 ≤ K * X ^ 2 * μ ^ 3 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ ≤ (B * μ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha2 2
      _ = B ^ 2 * μ ^ 2 := by ring
      _ ≤ (avg (fun S => L S ^ 4) * μ) * μ ^ 2 :=
          mul_le_mul_of_nonneg_right hB2 (sq_nonneg _)
      _ ≤ (K * X ^ 2 * μ) * μ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hμ0) (sq_nonneg _)
      _ = K * X ^ 2 * μ ^ 3 := by ring
  have hX4 : X ^ 4 ≤ 16 * (K * X ^ 2 * μ ^ 3) := by
    calc X ^ 4 ≤ (2 * a) ^ 4 := pow_le_pow_left₀ hX0 hXa 4
      _ = 16 * a ^ 4 := by ring
      _ ≤ _ := by linarith
  have hP : avg (fun S => D S ^ 2) = 4 * μ := by
    rw [hμ, ← avg_mul_left]; congr 1; funext S; exact hDI S
  rw [hP]
  rcases hX0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have hX2 : 0 < X ^ 2 := by positivity
    have : X ^ 2 ≤ 16 * K * μ ^ 3 := by
      by_contra hc
      push Not at hc
      have : 16 * (K * X ^ 2 * μ ^ 3) < X ^ 2 * X ^ 2 := by nlinarith
      nlinarith
    calc X ^ 2 ≤ 16 * K * μ ^ 3 := this
      _ = K * (4 * μ) ^ 3 / 4 := by ring

/-- The arithmetic of the fourth-moment dichotomy: if `P - 4ε ≤ X` and `X² ≤ K P³ / 4`
(with `ε ≥ 0`, `K > 0`), then `P ≤ 8ε` or `P ≥ 1/K`. -/
lemma dichotomy_arith_fm {P ε X K : ℝ} (hε : 0 ≤ ε) (hK : 0 < K) (hlow : P - 4 * ε ≤ X)
    (hX : X ^ 2 ≤ K * P ^ 3 / 4) : P ≤ 8 * ε ∨ 1 / K ≤ P := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  have hP : 0 < P := by linarith
  have hX2 : P / 2 ≤ X := by linarith
  have h3 : (P / 2) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hX2 2
  have h4 : 1 ≤ K * P := by nlinarith
  have h5 : 1 / K ≤ P := by rw [div_le_iff₀ hK]; linarith
  linarith

end FMDichotomy


/-- **Lemma 8.2**, uniform in the density: for `0 < p₀ ≤ 1/2` and `k` there is `J > 0` such that
for every `±1` function `f` on a slice with `p₀ ≤ r/n ≤ 1 - p₀` and every pair `i, j`, either
`P_{ij}[f] ≤ 8‖f^{>k}‖²` or `P_{ij}[f] ≥ J`. -/
theorem pairwise_dichotomy_uniform (p₀ : ℝ) (hp₀ : 0 < p₀) (hp₀h : p₀ ≤ 1 / 2) (k : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p₀ ≤ (r : ℝ) / n → (r : ℝ) / n ≤ 1 - p₀ →
      ∀ f : Slice n r → ℝ, IsPlusMinusOne f → ∀ i j : Fin n,
        pairwiseSliceInfluence f i j ≤ 8 * sliceNormSq (highPart k f) ∨
          J ≤ pairwiseSliceInfluence f i j := by
  obtain ⟨K, hK, hFM⟩ := FourthMoment.slice_fourth_moment_uniform p₀ hp₀ hp₀h k
  refine ⟨1 / K, by positivity, ?_⟩
  intro n r hrn hn hlo hhi f hf i j
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp at hlo
      linarith
    · exact h
  have hrn' : r < n := by
    rcases Nat.lt_or_ge r n with h | h
    · exact h
    · have : (r : ℝ) / n = 1 := by
        rw [div_eq_one_iff_eq hnR.ne']
        exact_mod_cast le_antisymm hrn h
      linarith
  set σ : Equiv.Perm (Fin n) := Equiv.swap i j with hσdef
  have hσ : σ⁻¹ = σ := Equiv.swap_inv i j
  set P := pairwiseSliceInfluence f i j with hPdef
  have hP : P = permDiff f σ := pairwise_eq_permDiff f i j
  set ε := sliceNormSq (highPart k f) with hεdef
  have hε : 0 ≤ ε := sliceNormSq_nonneg _
  set D : Slice n r → ℝ := fun S => f S - f (σ • S) with hD
  have hsplit := permDiff_split hr hrn' σ hσ k f
  have hHigh : permDiff (highPart k f) σ ≤ 4 * ε := permDiff_le_four_mul _ σ
  have hlow : P - 4 * ε ≤ permDiff (lowPart k f) σ := by linarith
  have hX : permDiff (lowPart k f) σ = avg (fun S => lowPart k D S ^ 2) :=
    permDiff_lowPart_eq hr hrn' σ hσ k f
  have hPD : P = avg (fun S => D S ^ 2) := by rw [hP]; rfl
  have hcore := pair_low_sq_le hr hrn' hK.le (fun u hu => hFM hrn hn hlo hhi u hu) D
    (fun S => diff_values (hf S) (hf (σ • S)))
  rw [← hX, ← hPD] at hcore
  exact dichotomy_arith_fm hε hK hlow hcore


/-- **Lemma 8.2** at a fixed density `p = r/n ∈ (0,1)`: there is `J > 0` with
`P_{ij}[f] ≤ 8‖f^{>k}‖²` or `P_{ij}[f] ≥ J` for every `±1` function `f` and every pair `i, j`. -/
theorem pairwise_dichotomy (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ∃ J : ℝ, 0 < J ∧ ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ f : Slice n r → ℝ, IsPlusMinusOne f → ∀ i j : Fin n,
        pairwiseSliceInfluence f i j ≤ 8 * sliceNormSq (highPart k f) ∨
          J ≤ pairwiseSliceInfluence f i j := by
  obtain ⟨J, hJ, H⟩ := pairwise_dichotomy_uniform (min p (1 - p)) (lt_min hp0 (by linarith))
    (by have := min_le_left p (1 - p); have := min_le_right p (1 - p); linarith) k
  refine ⟨J, hJ, fun {n r} hrn hn hpr f hf i j => H hrn hn ?_ ?_ f hf i j⟩
  · rw [← hpr]; exact min_le_left _ _
  · rw [← hpr]; have := min_le_right p (1 - p); linarith


section Boundary

variable {n r : ℕ}

lemma pairwise_eq_zero_of_boundary (h : r = 0 ∨ r = n) (f : Slice n r → ℝ) (i j : Fin n) :
    pairwiseSliceInfluence f i j = 0 := by
  have hz : ∀ S : Slice n r, ¬ (i ∈ S.val ∧ j ∉ S.val) ∧ ¬ (j ∈ S.val ∧ i ∉ S.val) := by
    intro S
    rcases h with rfl | rfl
    · have : S.val = ∅ := Finset.card_eq_zero.mp S.2
      simp [this]
    · have : S.val = Finset.univ := Finset.eq_univ_of_card _ (by simpa using S.2)
      simp [this]
  unfold pairwiseSliceInfluence avg
  have : ∀ S : Slice n r, (if h : i ∈ S.val ∧ j ∉ S.val then
        (f S - f (Slice.swap S i h.1 j h.2)) ^ 2
      else if h : j ∈ S.val ∧ i ∉ S.val then
        (f S - f (Slice.swap S j h.1 i h.2)) ^ 2
      else 0) = 0 := by
    intro S
    rw [dif_neg (hz S).1, dif_neg (hz S).2]
  simp [this]

/-- `Inf_ij[F] ≤ Inf_ij[f] ≤ Inf_ij[F] + 4‖f^{>k}‖²` for `F = f^{≤k}`. -/
theorem pairwiseInfluence_lowPart_le (hle : r ≤ n) (k : ℕ) (f : Slice n r → ℝ) (i j : Fin n) :
    pairwiseSliceInfluence (lowPart k f) i j ≤ pairwiseSliceInfluence f i j ∧
      pairwiseSliceInfluence f i j ≤
        pairwiseSliceInfluence (lowPart k f) i j + 4 * sliceNormSq (highPart k f) := by
  by_cases hb : r = 0 ∨ r = n
  · rw [pairwise_eq_zero_of_boundary hb, pairwise_eq_zero_of_boundary hb]
    have := sliceNormSq_nonneg (highPart k f)
    constructor <;> linarith
  · have hr : 0 < r := by omega
    have hrn : r < n := by omega
    have hσ : (Equiv.swap i j)⁻¹ = Equiv.swap i j := Equiv.swap_inv i j
    have hs := permDiff_split hr hrn (Equiv.swap i j) hσ k f
    have hH := permDiff_le_four_mul (highPart k f) (Equiv.swap i j)
    have hH0 := permDiff_nonneg (highPart k f) (Equiv.swap i j)
    have hL0 := permDiff_nonneg (lowPart k f) (Equiv.swap i j)
    simp only [pairwise_eq_permDiff]
    constructor <;> linarith

end Boundary


section Junta

variable {n r : ℕ}

lemma comp_swap_eq_of_pairwise_zero {f : Slice n r → ℝ} {i j : Fin n}
    (hz : pairwiseSliceInfluence f i j = 0) (S : Slice n r) :
    f ((Equiv.swap i j) • S) = f S := by
  rw [pairwise_eq_permDiff] at hz
  unfold permDiff avg at hz
  have hcard : (0 : ℝ) < (Fintype.card (Slice n r) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨S⟩
  have hsum : ∑ T : Slice n r, (f T - f ((Equiv.swap i j) • T)) ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp hz with h | h
    · exact h
    · exact absurd h hcard.ne'
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun T _ => sq_nonneg _)).mp hsum S (Finset.mem_univ S)
  have h2 : f S - f ((Equiv.swap i j) • S) = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
  linarith

/-- If all pairwise influences outside `J` vanish, `f` depends only on the coordinates in `J`. -/
lemma sliceDependsOn_of_pairwise_zero (J : Finset (Fin n)) {f : Slice n r → ℝ}
    (hz : ∀ i j, i ∉ J → j ∉ J → pairwiseSliceInfluence f i j = 0) : SliceDependsOn J f := by
  classical
  intro σ hσ S
  have hJiff : ∀ x, σ x ∈ J ↔ x ∈ J := by
    intro x
    constructor
    · intro h
      have h1 := hσ (σ x) h
      have h2 : σ x = x := σ.injective h1
      rwa [h2] at h
    · intro h
      rwa [hσ x h]
  have hp : ∀ x, (fun y => y ∉ J) (σ x) ↔ (fun y => y ∉ J) x := fun x => not_congr (hJiff x)
  have hmain : ∀ τ : Equiv.Perm {x : Fin n // x ∉ J}, f ((Equiv.Perm.ofSubtype τ) • S) = f S := by
    intro τ
    induction τ using Equiv.Perm.swap_induction_on generalizing S with
    | one => simp
    | swap_mul τ x y hxy ih =>
      rw [map_mul, Equiv.Perm.ofSubtype_swap_eq, mul_smul,
        comp_swap_eq_of_pairwise_zero (hz _ _ x.2 y.2)]
      exact ih S
  have hσ' : ∀ x, σ x ≠ x → x ∉ J := fun x hx hxJ => hx (hσ x hxJ)
  have := hmain (σ.subtypePerm hp)
  rw [Equiv.Perm.ofSubtype_subtypePerm hp hσ'] at this
  exact this


lemma highPart_eq_zero_of_degree {n r : ℕ} (hr : 0 < r) (hrn : r < n) {k : ℕ} {f : Slice n r → ℝ}
    (hdeg : HasDegreeAtMost k f) : highPart k f = 0 := by
  rw [highPart_eq_dampOp hr hrn]
  funext S
  unfold dampOp
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases h : k < s
  · have := hdeg s h
    simp [this]
  · simp [h]

lemma avg_sq_le_one_of_pm {n r : ℕ} {f : Slice n r → ℝ} (hf : IsPlusMinusOne f) :
    avg (fun S : Slice n r => f S ^ 2) ≤ 1 := by
  have h1 : avg (fun S : Slice n r => f S ^ 2) ≤ avg (fun _ : Slice n r => (1 : ℝ)) :=
    avg_le_avg' fun S => by rcases hf S with h | h <;> simp [h]
  refine h1.trans ?_
  unfold avg
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self_le_one _

/-- **Corollary 8.4**: for `p ∈ (0,1)` and `k` there is `M` such that every `±1` function of
degree at most `k` on a slice of density `p = r/n` is an `M`-junta. -/
theorem degree_junta (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) :
    ∃ M : ℕ, ∀ {n r : ℕ}, r ≤ n → 0 < n → p = (r : ℝ) / n →
      ∀ f : Slice n r → ℝ, IsPlusMinusOne f → HasDegreeAtMost k f → SliceJunta M f := by
  obtain ⟨J, hJ, hD⟩ := pairwise_dichotomy p hp0 hp1 k
  obtain ⟨C, hC, hjunta⟩ := slice_junta_lemma
  refine ⟨⌈C * (4 * k) / J⌉₊, ?_⟩
  intro n r hrn hn hp f hf hdeg
  by_cases hb : r = 0 ∨ r = n
  · exact ⟨∅, by simp, sliceDependsOn_of_pairwise_zero _
      fun i j _ _ => pairwise_eq_zero_of_boundary hb f i j⟩
  · have hr : 0 < r := by omega
    have hrn' : r < n := by omega
    obtain ⟨Jset, hcard, hout⟩ := hjunta f J hJ
    have hT : ∑ i : Fin n, sliceInfluence f i ≤ 4 * k := by
      have h1 := poincare_slice_upper hr hrn' f k hdeg
      have h2 := avg_sq_le_one_of_pm hf
      have h3 : 0 ≤ (avg f) ^ 2 := sq_nonneg _
      have hk : (0 : ℝ) ≤ 4 * k := by positivity
      nlinarith
    refine ⟨Jset, ?_, sliceDependsOn_of_pairwise_zero Jset ?_⟩
    · have h1 : (Jset.card : ℝ) ≤ C * (4 * k) / J := by
        refine hcard.trans ?_
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hT hC.le) hJ.le
      exact_mod_cast h1.trans (Nat.le_ceil _)
    · intro i j hi hj
      have hlt := hout i j hi hj
      have hnn := pairwise_nonneg' f i j
      rcases hD hrn hn hp f hf i j with h | h
      · have h0 : highPart k f = 0 := highPart_eq_zero_of_degree hr hrn' hdeg
        have : sliceNormSq (highPart k f) = 0 := by
          rw [h0]; simp [sliceNormSq, avg]
        rw [this] at h
        linarith
      · linarith

end Junta

end

end Applications

end

end Invariance.FKMW
