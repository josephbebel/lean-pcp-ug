import Slice.Harmonic.L2Orthogonality
import Invariance.FKMW.SimilarSlices.Coupling
import Invariance.FKMW.SimilarSlices.CharacterNorm
import Invariance.FKMW.SimilarSlices.L2PLike
import Boolean.Cube.Parseval
import Invariance.FKMW.SimilarSlices.DerivativeBound
import Invariance.FKMW.SliceToCube.BinomialMixture
import Invariance.FKMW.SliceToCube.Telescope
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Slice.Harmonic.Polynomial.Uniqueness
import Slice.Johnson.SpectralBounds
import Slice.Fourier.Eigenspaces
open Finset

namespace Invariance.FKMW
open Slice Probability

open BigOperators Real MeasureTheory Slice.Fourier

/-!
# Centering a slice function

Lemmas about centering a slice function (`f ↦ f - avg f`) and translating the test function
`ψ ↦ ψ(· + avg f)` to compensate. Centering preserves variance, influences and the positive-degree
parts of `f`, and leaves the cube, Gaussian and slice expectations of the test function unchanged,
so the invariance principle for slice functions reduces to the case `avg f = 0`.
-/

namespace CenteredSlice

variable {n r : ℕ}
variable {p : ℝ}

/-- The centered function `S ↦ f S - avg f`, which has slice average zero. -/
noncomputable def centered [Nonempty (Slice n r)] (f : Slice n r → ℝ) : Slice n r → ℝ :=
  fun S => f S - avg f

/-- The test function `ψ` translated by the average of `f`: `t ↦ ψ (t + avg f)`, so that
`translateByAvg f ψ ∘ centered f = ψ ∘ f`. -/
noncomputable def translateByAvg [Nonempty (Slice n r)] (f : Slice n r → ℝ) (ψ : ℝ → ℝ) : ℝ → ℝ :=
  fun t => ψ (t + avg f)

lemma centered_def [Nonempty (Slice n r)] (f : Slice n r → ℝ) :
    centered f = fun S => f S - avg f := rfl

lemma translateByAvg_def [Nonempty (Slice n r)] (f : Slice n r → ℝ) (ψ : ℝ → ℝ) :
    translateByAvg f ψ = fun t => ψ (t + avg f) := rfl

lemma r_pos_of_prob_ratio (hn_pos : 0 < n) (hp : p = (r : ℝ) / (n : ℝ))
    (hp_pos : 0 < p) : 0 < r := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdiv : 0 < (r : ℝ) / (n : ℝ) := by simpa [hp] using hp_pos
  rcases (div_pos_iff).1 hdiv with ⟨hr_posR, _⟩ | ⟨_, hn_negR⟩
  · exact Nat.cast_pos.mp hr_posR
  · exfalso
    exact (not_lt_of_gt hn_posR) hn_negR

lemma r_lt_n_of_prob_ratio (hn_pos : 0 < n) (hp : p = (r : ℝ) / (n : ℝ))
    (hp_lt_one : p < 1) : r < n := by
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hdiv : (r : ℝ) / (n : ℝ) < 1 := by simpa [hp] using hp_lt_one
  have hr_lt_nR : (r : ℝ) < (n : ℝ) := (div_lt_one hn_posR).1 hdiv
  exact_mod_cast hr_lt_nR

end CenteredSlice

lemma nonempty_slice_of_le {n r : ℕ} (hrn : r ≤ n) : Nonempty (Slice n r) :=
  Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)

lemma avg_sub_const {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ) :
    avg (fun x : α => f x - c) = avg f - c := by
  classical
  unfold avg
  have hcard : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  calc
    (Finset.univ.sum (fun x : α => f x - c)) / (Fintype.card α : ℝ)
        = ((Finset.univ.sum f) - (Fintype.card α : ℝ) * c) / (Fintype.card α : ℝ) := by
            simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    _ = (Finset.univ.sum f) / (Fintype.card α : ℝ) - c := by
          field_simp [hcard]
    _ = avg f - c := rfl

lemma avg_sq_sub_avg_eq_var {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) :
    avg (fun x : α => (f x - avg f) ^ 2) = avg (fun x : α => (f x) ^ 2) - (avg f) ^ 2 := by
  classical
  unfold avg
  set N : ℝ := (Fintype.card α : ℝ)
  have hN : N ≠ 0 := by
    have : (Fintype.card α : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
    simp [N]
  set μ : ℝ := (Finset.univ.sum f) / N
  have hsum_center :
      (Finset.univ.sum (fun x : α => (f x - μ) ^ 2)) / N
        =
        (Finset.univ.sum (fun x : α => (f x) ^ 2)) / N - μ ^ 2 := by
    have hsum_mean : Finset.univ.sum f = N * μ := by
      dsimp [μ]
      field_simp [hN]
    have hsum_raw :
        Finset.univ.sum (fun x : α => (f x - μ) ^ 2)
          =
          Finset.univ.sum (fun x : α => (f x) ^ 2) - N * μ ^ 2 := by
      have hpoint :
          (fun x : α => (f x - μ) ^ 2) =
            fun x : α => (f x) ^ 2 - (2 * μ) * (f x) + μ ^ 2 := by
        funext x
        ring
      calc
        Finset.univ.sum (fun x : α => (f x - μ) ^ 2)
            = Finset.univ.sum (fun x : α => (f x) ^ 2 - (2 * μ) * (f x) + μ ^ 2) := by
                simp [hpoint]
        _ = Finset.univ.sum (fun x : α => (f x) ^ 2) -
              (2 * μ) * (Finset.univ.sum f) +
              N * μ ^ 2 := by
                have hmul :
                    Finset.univ.sum (fun x : α => (2 * μ) * f x) =
                      (2 * μ) * (Finset.univ.sum f) := by
                  simpa using
                    (Finset.mul_sum (s := (Finset.univ : Finset α)) (a := (2 * μ)) (f := f)).symm
                have hconst :
                    Finset.univ.sum (fun _x : α => μ ^ 2) = N * μ ^ 2 := by
                  simp [Finset.sum_const, nsmul_eq_mul, N]
                calc
                  Finset.univ.sum (fun x : α => (f x) ^ 2 - (2 * μ) * f x + μ ^ 2)
                      =
                      Finset.univ.sum (fun x : α => (f x) ^ 2 - (2 * μ) * f x) +
                        Finset.univ.sum (fun _x : α => μ ^ 2) := by
                          simp [Finset.sum_add_distrib]
                  _ =
                      (Finset.univ.sum (fun x : α => (f x) ^ 2) -
                        Finset.univ.sum (fun x : α => (2 * μ) * f x)) +
                        N * μ ^ 2 := by
                          simp [Finset.sum_sub_distrib, hconst]
                  _ =
                      (Finset.univ.sum (fun x : α => (f x) ^ 2) -
                        (2 * μ) * (Finset.univ.sum f)) +
                        N * μ ^ 2 := by
                          simp [hmul]
                  _ =
                      Finset.univ.sum (fun x : α => (f x) ^ 2) -
                        (2 * μ) * (Finset.univ.sum f) +
                        N * μ ^ 2 := by
                          ring
        _ = Finset.univ.sum (fun x : α => (f x) ^ 2) - N * μ ^ 2 := by
              simp [hsum_mean]
              ring
    rw [hsum_raw, sub_div]
    simp only [ne_eq, hN, not_false_eq_true, mul_div_cancel_left₀, sub_eq_add_neg, add_comm]
  simpa [μ, N] using hsum_center

lemma pairwiseSliceInfluence_sub_const {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (c : ℝ) (i j : Fin n) :
    pairwiseSliceInfluence (fun S : Slice n r => f S - c) i j = pairwiseSliceInfluence f i j := by
  classical
  unfold pairwiseSliceInfluence avg
  congr 1
  · apply Finset.sum_congr rfl
    intro S _
    by_cases h : i ∈ S.val ∧ j ∉ S.val
    · have hswap :
          (f S - c - (f (Slice.swap S i h.1 j h.2) - c)) =
            (f S - f (Slice.swap S i h.1 j h.2)) := by ring
      simp only [h, not_false_eq_true, and_self, ↓reduceDIte, sub_sub_sub_cancel_right]
    · by_cases h' : j ∈ S.val ∧ i ∉ S.val
      · have hswap :
            (f S - c - (f (Slice.swap S j h'.1 i h'.2) - c)) =
              (f S - f (Slice.swap S j h'.1 i h'.2)) := by ring
        simp only [h', not_true_eq_false, and_self, ↓reduceDIte, not_false_eq_true,
          sub_sub_sub_cancel_right]
      · simp [h, h']

lemma sliceInfluence_sub_const {n r : ℕ} [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) (c : ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) (fun S : Slice n r => f S - c) i =
      sliceInfluence (n := n) (r := r) f i := by
  classical
  unfold sliceInfluence
  simp [pairwiseSliceInfluence_sub_const]

lemma harmonicExtension_sub_const {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (f : Slice n r → ℝ) (c : ℝ) :
    harmonicExtension (n := n) (r := r) (fun S => f S - c) =
      fun x => harmonicExtension (n := n) (r := r) f x - c := by
  classical
  have hfun : (fun S : Slice n r => f S - c) = f + (fun _ : Slice n r => (-c)) := by
    funext S; simp; ring
  have hadd :=
    harmonicExtension_add (n := n) (r := r) hrn f (fun _ : Slice n r => (-c))
  have hconst :
      harmonicExtension (n := n) (r := r) (fun _ : Slice n r => (-c)) = fun _ => (-c) := by
    simpa using (harmonicExtension_const (n := n) (r := r) hrn (-c))
  have hadd' :
      harmonicExtension (n := n) (r := r) (fun S : Slice n r => f S - c) =
        harmonicExtension (n := n) (r := r) f +
          harmonicExtension (n := n) (r := r) (fun _ : Slice n r => (-c)) := by
    simpa [hfun] using hadd
  funext x
  have hx := congrArg (fun h => h x) hadd'
  simpa [hconst, sub_eq_add_neg, Pi.add_apply] using hx

lemma degreeProj_const_eq_zero_of_pos {n r s : ℕ} [DecidableEq (Fin n)]
    (hr : 0 < r) (hrn : r < n) (hs_pos : 0 < s) (c : ℝ) :
    degreeProj (m := n) (k := r) s (fun _ : Slice n r => c) = 0 := by
  classical
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  by_cases hs_bound : s ≤ maxDeg n r
  · have hconst_mem :
        (fun _ : Slice n r => c) ∈ _root_.Slice.Fourier.Edeg n r 0 := by
      unfold _root_.Slice.Fourier.Edeg
      rw [Module.End.mem_eigenspace_iff]
      rw [lambdaDeg_zero]
      simp only [one_smul]
      ext S
      simpa using congrFun (_root_.Slice.markovOp_preserves_constants (n := n) (r := r) hr hrn c) S
    have hs_ne : s ≠ 0 := Nat.ne_of_gt hs_pos
    simpa [hs_ne] using
      (degreeProj_eq_zero_of_mem_Edeg (n := n) (r := r) (s := s) (d := 0)
        hr hrn hs_bound (by omega : 0 ≤ maxDeg n r) hs_ne (fun _ => c) hconst_mem)
  · have hs_gt : maxDeg n r < s := Nat.lt_of_not_ge hs_bound
    simpa using
      (_root_.Slice.SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg (n := n) (r := r) hr hrn s hs_gt
        (fun _ : Slice n r => c))

lemma LipschitzWith.add_const_right {C : NNReal} {ψ : ℝ → ℝ} (hψ : LipschitzWith C ψ) (c : ℝ) :
    LipschitzWith C (fun t : ℝ => ψ (t + c)) := by
  refine LipschitzWith.of_dist_le_mul ?_
  intro x y
  simpa [Real.dist_eq, add_sub_add_right_eq_sub] using (hψ.dist_le_mul (x + c) (y + c))

lemma two_mul_d_le_of_n_large {n d : ℕ} {p : ℝ}
    (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p))) :
    2 * d ≤ n := by
  by_cases hd0 : d = 0
  · simp [hd0]
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
  have hp1_pos : 0 < (1 - p) := sub_pos.mpr hp_lt_one
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos hp1_pos
  have hp1p_le_quarter : p * (1 - p) ≤ (1 / 4 : ℝ) := by
    calc
      p * (1 - p) = (1 / 4 : ℝ) - (p - 1 / 2) ^ 2 := by ring
      _ ≤ 1 / 4 := sub_le_self _ (sq_nonneg _)
  have hinv_ge_four : (4 : ℝ) ≤ 1 / (p * (1 - p)) := by
    have h :=
      (one_div_le_one_div_of_le hp1p_pos hp1p_le_quarter :
        (1 / (1 / 4 : ℝ)) ≤ 1 / (p * (1 - p)))
    simpa using h
  have hn_ge_four_d2 : (4 : ℝ) * (d : ℝ) ^ 2 ≤ (n : ℝ) := by
    have : (d ^ 2 : ℝ) * (4 : ℝ) ≤ (d ^ 2 : ℝ) * (1 / (p * (1 - p))) := by
      have hd2_nonneg : 0 ≤ (d ^ 2 : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_left hinv_ge_four hd2_nonneg
    calc
      (4 : ℝ) * (d : ℝ) ^ 2 = (d ^ 2 : ℝ) * (4 : ℝ) := by ring
      _ ≤ (d ^ 2 : ℝ) * (1 / (p * (1 - p))) := this
      _ = (d ^ 2 : ℝ) / (p * (1 - p)) := by simp [div_eq_mul_inv]
      _ ≤ (n : ℝ) := hn_large
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by
    have : 1 ≤ d := (Nat.succ_le_iff).2 hd_pos
    exact_mod_cast this
  have h2d_le : (2 * d : ℝ) ≤ (n : ℝ) := by
    have hd_nonneg : 0 ≤ (d : ℝ) := by positivity
    have hd_le_sq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
      simpa [pow_two] using mul_le_mul_of_nonneg_left hd_one hd_nonneg
    have htwo_mul : (2 : ℝ) * (d : ℝ) ≤ (2 : ℝ) * ((d : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_left hd_le_sq (by norm_num)
    have hd2_nonneg : 0 ≤ (d : ℝ) ^ 2 := by positivity
    have htwo_le_four : (2 : ℝ) * ((d : ℝ) ^ 2) ≤ (4 : ℝ) * ((d : ℝ) ^ 2) := by
      exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4) hd2_nonneg
    have : (2 * d : ℝ) ≤ (4 : ℝ) * (d : ℝ) ^ 2 := by
      calc
        (2 * d : ℝ) = (2 : ℝ) * (d : ℝ) := by norm_num
        _ ≤ (2 : ℝ) * ((d : ℝ) ^ 2) := htwo_mul
        _ ≤ (4 : ℝ) * ((d : ℝ) ^ 2) := htwo_le_four
    exact le_trans this hn_ge_four_d2
  exact_mod_cast h2d_le

lemma slice_eq_const_avg_of_degreeProj_eq_zero_pos {n r : ℕ} [DecidableEq (Fin n)]
    [Nonempty (Slice n r)]
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ)
    (hdeg : ∀ s : ℕ, 0 < s → degreeProj s f = 0) :
    f = fun _ => avg f := by
  classical
  -- Normalize `DecidableEq` so `degreeProj` arguments match downstream lemmas.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have hcomplete :=
    _root_.Slice.degreeProj_sum_eq (n := n) (r := r) (hr := hr) (hrn := hrn) f
  have hdeg0 :=
    _root_.Slice.SpectralUtils.degreeProj_zero_eq_avg (n := n) (r := r) hr hrn f
  ext S
  have hsum :
      (∑ t ∈ Finset.range (maxDeg n r + 1), degreeProj t f S) = degreeProj 0 f S := by
    classical
    refine (Finset.sum_eq_single (s := Finset.range (maxDeg n r + 1))
      (f := fun t => degreeProj t f S) 0 ?_ ?_)
    · intro t ht ht0
      have ht_pos : 0 < t := Nat.pos_of_ne_zero ht0
      have htdeg : degreeProj t f = 0 := hdeg t ht_pos
      simpa using congrArg (fun g => g S) htdeg
    · intro h0not
      have h0mem : 0 ∈ Finset.range (maxDeg n r + 1) := by simp
      exact False.elim (h0not h0mem)
  have hfS :
      (∑ t ∈ Finset.range (maxDeg n r + 1), degreeProj t f S) = f S := by
    simpa using congrArg (fun g => g S) hcomplete
  calc
    f S = ∑ t ∈ Finset.range (maxDeg n r + 1), degreeProj t f S := hfS.symm
    _ = degreeProj 0 f S := hsum
    _ = avg f := by simpa using congrArg (fun g => g S) hdeg0

namespace CenteredSlice
open Boolean

variable {n r : ℕ} [Nonempty (Slice n r)]

lemma avg_centered_eq_zero (f : Slice n r → ℝ) :
    avg (centered f) = 0 := by
  have : avg (centered f) = avg f - avg f := by
    simpa [centered_def] using (avg_sub_const (f := f) (avg f))
  simpa using this

lemma var_centered_eq_var (f : Slice n r → ℝ) :
    avg (fun S : Slice n r => (centered f S) ^ 2) =
      avg (fun S : Slice n r => (f S) ^ 2) - (avg f) ^ 2 := by
  simpa [centered_def] using (avg_sq_sub_avg_eq_var (f := f))

lemma var_centered_le_one_of_var_le_one (f : Slice n r → ℝ)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1) :
    avg (fun S : Slice n r => (centered f S) ^ 2) - (avg (centered f)) ^ 2 ≤ 1 := by
  have hmain : avg (fun S : Slice n r => (centered f S) ^ 2) ≤ 1 := by
    rw [var_centered_eq_var]
    exact hVar
  simpa [avg_centered_eq_zero] using hmain

lemma sliceInfluence_centered_eq (f : Slice n r → ℝ) (i : Fin n) :
    sliceInfluence (n := n) (r := r) (centered f) i =
      sliceInfluence (n := n) (r := r) f i := by
  simpa [centered_def] using sliceInfluence_sub_const (f := f) (c := avg f) i

lemma sliceInfluence_le_of_centered (f : Slice n r → ℝ) (τ : ℝ)
    (hτ : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ τ) :
    ∀ i : Fin n, sliceInfluence (n := n) (r := r) (centered f) i ≤ τ := by
  intro i
  simpa [sliceInfluence_centered_eq] using hτ i

lemma degreeProj_vanish_of_centered
    (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ)
    {d : ℕ}
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    ∀ s : ℕ, d < s → degreeProj s (centered f) = 0 := by
  intro s hs
  have hs_pos : 0 < s := lt_of_le_of_lt (Nat.zero_le d) hs
  have hdeg_const :
      degreeProj (m := n) (k := r) s (fun _ : Slice n r => (-avg f)) = 0 := by
    simpa using
      (degreeProj_const_eq_zero_of_pos (n := n) (r := r) (s := s) hr hrn hs_pos (-avg f))
  have hcentered :
      centered f = f + fun _ : Slice n r => -avg f := by
    funext S
    simp [centered_def, sub_eq_add_neg]
  calc
    degreeProj (m := n) (k := r) s (centered f)
        = degreeProj (m := n) (k := r) s (f + fun _ : Slice n r => -avg f) := by
            simp [hcentered]
    _ = degreeProj (m := n) (k := r) s f +
          degreeProj (m := n) (k := r) s (fun _ : Slice n r => -avg f) := by
            simpa using (degreeProj_map_add (n := n) (r := r) (d := s) f (fun _ => -avg f))
    _ = 0 := by simp [hdeg s hs, hdeg_const]

lemma harmonicExtension_centered_eq_sub_avg (hrn : r ≤ n) (f : Slice n r → ℝ) :
    harmonicExtension (n := n) (r := r) (centered f) =
      fun x => harmonicExtension (n := n) (r := r) f x - avg f := by
  simpa [centered_def] using
    (harmonicExtension_sub_const (n := n) (r := r) (hrn := hrn) (f := f) (c := avg f))

lemma harmonicExtensionBool_centered_eq_sub_avg (hrn : r ≤ n) (f : Slice n r → ℝ) :
    harmonicExtensionBool (n := n) (r := r) (centered f) =
      fun x => harmonicExtensionBool (n := n) (r := r) f x - avg f := by
  funext x
  simp [harmonicExtensionBool, harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f)]

lemma translate_lipschitzWith (f : Slice n r → ℝ) {C : NNReal} {ψ : ℝ → ℝ}
    (hψ : LipschitzWith C ψ) :
    LipschitzWith C (translateByAvg f ψ) := by
  simpa [translateByAvg_def] using (LipschitzWith.add_const_right (ψ := ψ) hψ (avg f))

lemma gaussianMeanP_translate_centered_eq (hrn : r ≤ n) (p : ℝ) (f : Slice n r → ℝ) (ψ : ℝ → ℝ) :
    gaussianMeanP n p (fun x => translateByAvg f ψ (harmonicExtension (n := n) (r := r) (centered f) x)) =
      gaussianMeanP n p (fun x => ψ (harmonicExtension (n := n) (r := r) f x)) := by
  unfold gaussianMeanP Gaussian.gaussianMean
  have hfun :
      (fun z : Fin n → ℝ =>
          translateByAvg f ψ
            (harmonicExtension (n := n) (r := r) (centered f)
              (fun i => p + Real.sqrt (p * (1 - p)) * z i))) =
        fun z : Fin n → ℝ =>
          ψ (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i)) := by
    funext z
    have hz :
        harmonicExtension (n := n) (r := r) (centered f) (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
          harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i) - avg f := by
      simp [harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f)]
    simp [translateByAvg_def, hz]
  simp [hfun]

lemma cubeMeanP_translate_centered_eq (hrn : r ≤ n) (p : ℝ) (f : Slice n r → ℝ) (ψ : ℝ → ℝ) :
    cubeMeanP n p (fun x => translateByAvg f ψ (harmonicExtensionBool (n := n) (r := r) (centered f) x)) =
      cubeMeanP n p (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
  have hheb :
      harmonicExtensionBool (n := n) (r := r) (centered f) =
        fun x => harmonicExtensionBool (n := n) (r := r) f x - avg f := by
    simpa using harmonicExtensionBool_centered_eq_sub_avg (hrn := hrn) (f := f)
  unfold cubeMeanP
  have hfun :
      (fun x : Fin n → Bool =>
          translateByAvg f ψ (harmonicExtensionBool (n := n) (r := r) (centered f) x) *
            ∏ i : Fin n, if x i then p else 1 - p) =
        fun x : Fin n → Bool =>
          ψ (harmonicExtensionBool (n := n) (r := r) f x) *
            ∏ i : Fin n, if x i then p else 1 - p := by
    funext x
    simp [translateByAvg_def, hheb]
  simp [hfun]

lemma sliceAvgBool_translate_centered_eq (hrn : r ≤ n) (f : Slice n r → ℝ) (ψ : ℝ → ℝ) :
    sliceAvgBool n r (fun x => translateByAvg f ψ (harmonicExtensionBool (n := n) (r := r) (centered f) x)) =
      sliceAvgBool n r (fun x => ψ (harmonicExtensionBool (n := n) (r := r) f x)) := by
  have hheb :
      harmonicExtensionBool (n := n) (r := r) (centered f) =
        fun x => harmonicExtensionBool (n := n) (r := r) f x - avg f := by
    simpa using harmonicExtensionBool_centered_eq_sub_avg (hrn := hrn) (f := f)
  simp [sliceAvgBool, hheb, translateByAvg_def, sub_eq_add_neg, add_left_comm, add_comm]

lemma gaussianCenteredSecondMoment_eq (hrn : r ≤ n) (p : ℝ) (f : Slice n r → ℝ) :
    gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) (centered f) x) ^ (2 : ℕ)) =
      gaussianMeanP n p (fun x => (harmonicExtension (n := n) (r := r) f x - avg f) ^ (2 : ℕ)) := by
  unfold gaussianMeanP Gaussian.gaussianMean
  have hfun :
      (fun z : Fin n → ℝ =>
          (harmonicExtension (n := n) (r := r) (centered f)
            (fun i => p + Real.sqrt (p * (1 - p)) * z i)) ^ (2 : ℕ)) =
        fun z : Fin n → ℝ =>
          (harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i) - avg f) ^
            (2 : ℕ) := by
    funext z
    have hz :
        harmonicExtension (n := n) (r := r) (centered f) (fun i => p + Real.sqrt (p * (1 - p)) * z i) =
          harmonicExtension (n := n) (r := r) f (fun i => p + Real.sqrt (p * (1 - p)) * z i) - avg f := by
      simp [harmonicExtension_centered_eq_sub_avg (hrn := hrn) (f := f)]
    simp [hz]
  simp [hfun]

end CenteredSlice

end Invariance.FKMW
