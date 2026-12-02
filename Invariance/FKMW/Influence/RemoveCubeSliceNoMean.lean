import Invariance.FKMW.Influence.RemoveCubeSlice
import Invariance.FKMW.Influence.CubeCentering
import Invariance.FKMW.Centering.Basic
open Finset

namespace Invariance.FKMW
open Slice Probability Boolean

open scoped BigOperators
open Real MeasureTheory Slice.Fourier

variable {n r : ℕ}

/-!
# Influence transfer without a mean bound

The affine cube-versus-slice influence bound
`cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree` holds without the
hypothesis `(avg f)² ≤ 1`: centering `f` changes neither its slice influences nor the cube
influences of its harmonic extension. Only `Var[f] ≤ 1` is then assumed, as in the paper, since
`Var[f] ≤ 1` does not bound `avg f`.
-/

/-- `cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree` without the
mean bound: for `f` of degree at most `d` with `Var[f] ≤ 1`, `2d ≤ n`, `p = r/n ∈ (0, 1/2]` and
`n ≥ d²/(p(1-p))`, every cube influence of `harmonicExtensionBool f` is at most
`Kₙ α · Inf^s_i[f] + K_d · 2α`, with `α = 1 + 4d²/(p(1-p)n)`, `Kₙ = 2n/(p(1-p)(n-d))` and
`K_d = 2d/(p(1-p)(n-d))`. -/
lemma cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree_noMean
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (hn_pos : 0 < n)
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (hd_small : 2 * d ≤ n)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_le_half : p ≤ 1/2)
    (hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)))
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1) :
    ∀ i : Fin n,
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
        ((2 * (n : ℝ) / (p * (1 - p) * (n - d))) *
            (1 + 4 * (d ^ 2 : ℝ) / (p * (1 - p) * n))) *
          sliceInfluence (n := n) (r := r) f i +
        ((2 * (d : ℝ) / (p * (1 - p) * (n - d))) *
            ((1 + 4 * (d^2 : ℝ) / (p * (1 - p) * n)) * 2)) := by
  intro i
  classical
  -- Use `instDecidableEqFin n`, the instance the lemmas below are stated with.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have : Nonempty (Slice n r) :=
    Fintype.card_pos_iff.mp (card_slice_pos (n := n) (m := r) hrn)
  -- Center `f` so `avg f0 = 0`, hence `hMean0` is trivial.
  let μ : ℝ := avg f
  let f0 : Slice n r → ℝ := CenteredSlice.centered f
  have havg0 : avg f0 = 0 := by
    simpa [f0] using (CenteredSlice.avg_centered_eq_zero (f := f))
  have hMean0 : (avg f0) ^ 2 ≤ 1 := by
    simp [havg0]
  have hVar0 : avg (fun S : Slice n r => f0 S ^ 2) - (avg f0) ^ 2 ≤ 1 := by
    simpa [f0] using (CenteredSlice.var_centered_le_one_of_var_le_one (f := f) hVar)
  have hsliceInfl0 : sliceInfluence (n := n) (r := r) f0 i = sliceInfluence (n := n) (r := r) f i := by
    simpa [f0] using (CenteredSlice.sliceInfluence_centered_eq (f := f) i)

  -- Degree-projection vanishing survives centering (constants live in degree 0).
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr0' : r = 0 := Nat.eq_zero_of_not_pos hr0
    have hp0 : p = 0 := by simp [hp, hr0']
    have : (0 : ℝ) < 0 := by
      simp [hp0] at hp_pos
    exact lt_irrefl (0 : ℝ) this
  have hr_lt_n : r < n := by
    by_contra h
    have hnle : n ≤ r := le_of_not_gt (by simpa [gt_iff_lt] using h)
    have hrn' : r = n := le_antisymm hrn hnle
    have hp1 : p = 1 := by
      -- `p = r/n = 1` if `r = n`.
      subst hrn'
      simp [hp, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)]
    have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by simpa [hp1] using hp_le_half
    nlinarith
  have hdeg0 : ∀ s : ℕ, d < s → degreeProj s f0 = 0 := by
    simpa [f0] using
      (CenteredSlice.degreeProj_vanish_of_centered (f := f) (d := d)
        (hr := hr_pos) (hrn := hr_lt_n) hdeg)

  -- Apply `cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree` to `f0`.
  have hmain0 :=
    cubeInfluenceBool_harmonicExtensionBool_le_sliceInfluence_affine_of_lowDegree
      (n := n) (r := r)
      (hrn := hrn) (hn_pos := hn_pos)
      (f := f0)
      (d := d) (hd := hd) (hdeg := hdeg0)
      (hd_small := hd_small)
      (p := p) (hp := hp) (hp_pos := hp_pos) (hp_le_half := hp_le_half)
      (hn_large := hn_large)
      (hVar := hVar0) (hMean := hMean0) i

  -- Rewrite the cube influence back from `f0` to `f` (constants do not affect cube influences).
  have hHE0 :
      harmonicExtensionBool f0 = fun x => harmonicExtensionBool f x - μ := by
    simpa [f0, μ] using
      (CenteredSlice.harmonicExtensionBool_centered_eq_sub_avg (hrn := hrn) (f := f))
  have hcubeInfl0 :
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f0) i =
        MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := by
    have hp_lt_one : p < 1 := lt_of_le_of_lt hp_le_half (by norm_num)
    calc
      MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f0) i
          =
          MultilinearPoly.cubeInfluenceBool n p (fun x => harmonicExtensionBool f x - μ) i := by
            simp [hHE0]
      _ = MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i := by
            simpa using
              (MultilinearPoly.cubeInfluenceBool_sub_const (n := n) (p := p) hp_pos hp_lt_one
                (f := harmonicExtensionBool f) i μ)

  simpa [hcubeInfl0, hsliceInfl0] using hmain0

end Invariance.FKMW
