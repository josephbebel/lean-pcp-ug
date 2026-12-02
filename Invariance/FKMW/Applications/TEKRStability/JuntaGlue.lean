import Invariance.FKMW.Applications.TEKRStability.Basic
import Invariance.FKMW.Applications.HarmonicProjection.TailBound
import Invariance.FKMW.Noise.Damping
import Invariance.FKMW.Centering.Basic

/-!
# From a `±1` slice junta to a junta family

The Kindler–Safra theorem on the slice outputs a `±1`-valued junta `h : Slice n k → ℝ`
(`SliceDependsOn J h`); the proof of Theorem 9.3 needs the corresponding family of `k`-sets
`famOf k h = {S : h S = -1}`.  This file shows that `famOf k h` is a junta family on `J`
(`famOf_eq_juntaFam`), that `‖(1 - 2·1_F) - h‖² = 4 |F △ famOf k h| / C(n,k)`
(`normSq_sub_famOf`), and that the degree of `h` transfers to `famOf k h`.
-/

namespace Invariance.FKMW

section

namespace Applications
open Slice

open scoped BigOperators

noncomputable section

variable {n : ℕ}

/-- The family of `k`-sets on which `h` takes the value `-1`. -/
def famOf (k : ℕ) (h : Slice n k → ℝ) : Finset (Finset (Fin n)) :=
  (Finset.univ.filter fun T : Slice n k => h T = -1).image Subtype.val

lemma mem_famOf {k : ℕ} {h : Slice n k → ℝ} {S : Finset (Fin n)} :
    S ∈ famOf k h ↔ ∃ T : Slice n k, T.1 = S ∧ h T = -1 := by
  simp [famOf]

lemma famOf_uniform (k : ℕ) (h : Slice n k → ℝ) : IsUniform k (famOf k h) := by
  intro A hA
  obtain ⟨T, rfl, -⟩ := mem_famOf.mp hA
  exact T.2

lemma famIndicator_famOf {k : ℕ} {h : Slice n k → ℝ} (hpm : IsPlusMinusOne h) (T : Slice n k) :
    famIndicator k (famOf k h) T = (1 - h T) / 2 := by
  have hmem : T.1 ∈ famOf k h ↔ h T = -1 := by
    rw [mem_famOf]
    constructor
    · rintro ⟨T', hT', hh⟩
      have : T' = T := Subtype.ext hT'
      rwa [this] at hh
    · intro hh; exact ⟨T, rfl, hh⟩
  unfold famIndicator
  rcases hpm T with h1 | h1
  · have : ¬ (T.1 ∈ famOf k h) := by rw [hmem, h1]; norm_num
    rw [if_neg this, h1]; norm_num
  · have : T.1 ∈ famOf k h := hmem.mpr h1
    rw [if_pos this, h1]; norm_num

lemma h_eq_one_sub_two_famOf {k : ℕ} {h : Slice n k → ℝ} (hpm : IsPlusMinusOne h)
    (T : Slice n k) : h T = 1 - 2 * famIndicator k (famOf k h) T := by
  rw [famIndicator_famOf hpm]; ring

lemma eq_of_inter_eq {k : ℕ} {J : Finset (Fin n)} {h : Slice n k → ℝ}
    (hJ : SliceDependsOn J h) {S T : Slice n k} (hST : S.1 ∩ J = T.1 ∩ J) : h S = h T := by
  obtain ⟨σ, hσJ, hσ⟩ := exists_perm_of_inter_eq (J := J) (S := S.1) (T := T.1)
    (S.2.trans T.2.symm) hST
  have hperm : permOnSlice σ S = T := Subtype.ext (by simpa [permOnSlice] using hσ)
  have := hJ σ hσJ S
  rw [hperm] at this
  exact this.symm

/-- A `SliceDependsOn J` function gives a junta family with the realised traces as patterns. -/
lemma famOf_eq_juntaFam {k : ℕ} {J : Finset (Fin n)} {h : Slice n k → ℝ}
    (hJ : SliceDependsOn J h) :
    famOf k h = juntaFam k J ((famOf k h).image fun S => S ∩ J) := by
  ext S
  simp only [juntaFam, Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image]
  constructor
  · intro hS
    obtain ⟨T, rfl, hT⟩ := mem_famOf.mp hS
    exact ⟨⟨Finset.subset_univ _, T.2⟩, T.1, mem_famOf.mpr ⟨T, rfl, hT⟩, rfl⟩
  · rintro ⟨⟨-, hcard⟩, S', hS', hSJ⟩
    obtain ⟨T', rfl, hT'⟩ := mem_famOf.mp hS'
    let T : Slice n k := ⟨S, hcard⟩
    have : h T' = h T := eq_of_inter_eq hJ (by simpa [T] using hSJ)
    exact mem_famOf.mpr ⟨T, rfl, this ▸ hT'⟩

lemma patterns_subset {k : ℕ} {J : Finset (Fin n)} (h : Slice n k → ℝ) :
    ∀ B ∈ (famOf k h).image (fun S => S ∩ J), B ⊆ J ∧ B.card ≤ k := by
  intro B hB
  obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hB
  refine ⟨Finset.inter_subset_right, ?_⟩
  calc (S ∩ J).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
    _ = k := famOf_uniform k h S hS

/-- `‖f - h‖²` for `f = 1 - 2·1_F`, `h = 1 - 2·1_G`, equals `4|F △ G|/C(n,k)`. -/
lemma normSq_sub_famOf {k : ℕ} (F : Finset (Finset (Fin n))) (hF : IsUniform k F)
    {h : Slice n k → ℝ} (hpm : IsPlusMinusOne h) :
    sliceNormSq (fun S => (1 - 2 * famIndicator k F S) - h S) =
      4 * ((symmDiff F (famOf k h)).card : ℝ) / (Nat.choose n k : ℝ) := by
  have hunif : IsUniform k (symmDiff F (famOf k h)) := by
    intro A hA
    rcases Finset.mem_symmDiff.mp hA with h' | h'
    · exact hF A h'.1
    · exact famOf_uniform k h A h'.1
  have hpt : ∀ S : Slice n k, ((1 - 2 * famIndicator k F S) - h S) ^ 2 =
      4 * famIndicator k (symmDiff F (famOf k h)) S := by
    intro S
    have h1 := famIndicator_famOf hpm S
    have hh : h S = 1 - 2 * famIndicator k (famOf k h) S := by rw [h1]; ring
    rw [hh]
    by_cases hA : S.1 ∈ F <;> by_cases hB : S.1 ∈ famOf k h <;>
      simp [famIndicator, hA, hB, Finset.mem_symmDiff] <;> norm_num
  unfold sliceNormSq
  have : (fun S : Slice n k => ((1 - 2 * famIndicator k F S) - h S) ^ 2) =
      fun S => 4 * famIndicator k (symmDiff F (famOf k h)) S := funext hpt
  rw [this, Probability.avg_mul_left, avg_famIndicator _ hunif]
  ring

lemma isPlusMinusOne_one_sub_two (k : ℕ) (F : Finset (Finset (Fin n))) :
    IsPlusMinusOne (fun S : Slice n k => 1 - 2 * famIndicator k F S) := by
  intro S
  by_cases hS : S.1 ∈ F <;> simp [famIndicator, hS] <;> norm_num

lemma degreeProj_one_sub_two {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {s : ℕ} (hs : 0 < s)
    (g : Slice n k → ℝ) :
    degreeProj (m := n) (k := k) s (fun S => 1 - 2 * g S) = fun S => -2 * degreeProj s g S := by
  have h1 := Invariance.FKMW.degreeProj_sub_fun (n := n) (r := k) s (fun _ => (1 : ℝ)) (fun S => 2 * g S)
  have h2 := degreeProj_const_eq_zero_of_pos (n := n) (r := k) (s := s) hk0 hkn hs 1
  have h3 := SpectralUtils.degreeProj_smul (n := n) (r := k) 2 s g
  rw [h1, h2, h3]
  funext S
  simp

lemma highPart_one_sub_two {k : ℕ} (hk0 : 0 < k) (hkn : k < n) (t : ℕ)
    (g : Slice n k → ℝ) :
    sliceNormSq (highPart t (fun S => 1 - 2 * g S)) = 4 * sliceNormSq (highPart t g) := by
  have h1 : highPart t (fun S => 1 - 2 * g S) = fun S => -2 * highPart t g S := by
    rw [highPart_eq_dampOp_cor hk0 hkn, highPart_eq_dampOp_cor hk0 hkn]
    funext S
    unfold Invariance.FKMW.dampOp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ≤ t
    · simp [hs]
    · have hs0 : 0 < s := by omega
      rw [degreeProj_one_sub_two hk0 hkn hs0]
      simp [hs]
  rw [h1]
  unfold sliceNormSq
  have : (fun S : Slice n k => (-2 * highPart t g S) ^ 2) = fun S => 4 * (highPart t g S) ^ 2 := by
    funext S; ring
  rw [this, Probability.avg_mul_left]

lemma hasDegreeAtMost_famOf {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {t : ℕ} {h : Slice n k → ℝ}
    (hpm : IsPlusMinusOne h) (hdeg : HasDegreeAtMost t h) :
    HasDegreeAtMost t (famIndicator k (famOf k h)) := by
  intro s hs
  have hs0 : 0 < s := by omega
  have hh : h = fun S => 1 - 2 * famIndicator k (famOf k h) S := funext (h_eq_one_sub_two_famOf hpm)
  have h1 := hdeg s hs
  rw [hh, degreeProj_one_sub_two hk0 hkn hs0] at h1
  funext S
  have := congrFun h1 S
  simp only [Pi.zero_apply] at this ⊢
  linarith

end

end Applications

end

end Invariance.FKMW
