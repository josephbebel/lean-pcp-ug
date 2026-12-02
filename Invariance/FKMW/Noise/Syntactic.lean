import Invariance.FKMW.Noise.Damping
import Slice.YoungBasis.Basic
import Slice.Harmonic.Equivariant.MonomialCoeff
open Finset Invariance.FKMW Slice.Fourier

/-!
# `heatOp ρ` is the syntactic noise operator `U_ρ`

Filmus–Kindler–Mossel–Wimmer (*Invariance principle on the slice*) apply `U_ρ` to the harmonic
multilinear polynomial syntactically, scaling the coefficient of `x_S` by `ρ^{|S|}`
(`MultilinearPoly.scaleByCard ρ`). Since `Σ_i ∂_i` commutes with `U_ρ` up to a factor `ρ`,
harmonicity is preserved, and on the homogeneous degree-`s` component `U_ρ` is multiplication by
`ρ^s`. Hence the harmonic extension of `heatOp ρ f = ∑ ρ^s f^{=s}` is `U_ρ` applied to the harmonic
extension of `f` (`toMultilinearPoly_harmonicExtension_heatOp`).
-/

namespace Invariance.FKMW

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory

noncomputable section

section

section
open Boolean Slice

section Aux

variable {n r : ℕ}

lemma harmonicOp_coeff' (p : MultilinearPoly n) (T : Finset (Fin n)) :
    (MultilinearPoly.harmonicOp p).coeff T =
      ∑ i : Fin n, if i ∈ T then 0 else p.coeff (insert i T) := rfl

/-- Scaling coefficients by `c^{|S|}` preserves harmonicity. -/
lemma harmonicOp_scaleByCard (c : ℝ) (p : MultilinearPoly n)
    (hp : MultilinearPoly.harmonicOp p = 0) :
    MultilinearPoly.harmonicOp (MultilinearPoly.scaleByCard c p) = 0 := by
  ext T
  have h : (MultilinearPoly.harmonicOp p).coeff T = 0 := by rw [hp]; rfl
  have h' : (MultilinearPoly.harmonicOp (MultilinearPoly.scaleByCard c p)).coeff T =
      c ^ (T.card + 1) * (MultilinearPoly.harmonicOp p).coeff T := by
    simp only [harmonicOp_coeff', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · simp [hi]
    · simp [hi]
  rw [h', h]
  simp

lemma hasDegreeAtMost_scaleByCard (c : ℝ) (p : MultilinearPoly n) (m : ℕ)
    (hp : MultilinearPoly.hasDegreeAtMost p m) :
    MultilinearPoly.hasDegreeAtMost (MultilinearPoly.scaleByCard c p) m := by
  intro S hS
  simp [hp S hS]

lemma harmonicOp_pureDegreePart_zero (p : MultilinearPoly n) :
    MultilinearPoly.harmonicOp (MultilinearPoly.pureDegreePart n 0 p) = 0 := by
  ext T
  rw [harmonicOp_coeff']
  simp only [MultilinearPoly.pureDegreePart_coeff]
  have : ∀ i : Fin n, (if i ∈ T then (0:ℝ) else
      if (insert i T).card = 0 then p.coeff (insert i T) else 0) = 0 := by
    intro i
    by_cases hi : i ∈ T
    · simp [hi]
    · simp [hi, Finset.card_insert_of_notMem hi]
  simp

lemma harmonicOp_pureDegreePart' (s : ℕ) (p : MultilinearPoly n)
    (hp : MultilinearPoly.harmonicOp p = 0) :
    MultilinearPoly.harmonicOp (MultilinearPoly.pureDegreePart n s p) = 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact harmonicOp_pureDegreePart_zero p
  · exact MultilinearPoly.harmonicOp_pureDegreePart_eq_zero hs p hp

/-- For `p` of degree at most `m`, `scaleByCard c p = ∑_{s ≤ m} c^s p^{=s}`. -/
lemma scaleByCard_eq_sum_pureDegreePart (c : ℝ) (p : MultilinearPoly n) (m : ℕ)
    (hp : MultilinearPoly.hasDegreeAtMost p m) :
    MultilinearPoly.scaleByCard c p =
      ∑ s ∈ Finset.range (m + 1), c ^ s • MultilinearPoly.pureDegreePart n s p := by
  ext S
  simp only [MultilinearPoly.coeff_sum, MultilinearPoly.scaleByCard_coeff]
  by_cases hS : S.card ≤ m
  · rw [Finset.sum_eq_single S.card]
    · simp
    · intro b _ hb
      simp [MultilinearPoly.pureDegreePart_coeff, Ne.symm hb]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hS)) h
  · have h0 : p.coeff S = 0 := hp S (not_le.1 hS)
    simp [h0, MultilinearPoly.pureDegreePart_coeff]

end Aux

/-- The harmonic extension of `heatOp ρ f` is the coefficient scaling `ρ^{|S|}` of the harmonic
extension of `f` (for `0 < r < n`). -/
theorem toMultilinearPoly_harmonicExtension_heatOp {n r : ℕ} (hr : 0 < r) (hrn : r < n) (ρ : ℝ)
    (f : Slice n r → ℝ) :
    toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) (heatOp ρ f)) =
      MultilinearPoly.scaleByCard ρ (toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f)) := by
  set F := toMultilinearPoly (n := n) (harmonicExtension (n := n) (r := r) f) with hF
  have hFh : MultilinearPoly.harmonicOp F = 0 := harmonicExtension_mem_harmonicSubmodule f
  have hFd : MultilinearPoly.hasDegreeAtMost F (maxDeg n r) := by
    obtain ⟨p, hp, hpe⟩ := (harmonicExtension_spec (n := n) (r := r) f).degree_le
    have : harmonicExtension (n := n) (r := r) f = p.eval := funext fun x => (hpe x).symm
    rw [hF, this, toMultilinearPoly_eval_eq]
    exact hp
  have hFs : ∀ s ∈ Finset.range (maxDeg n r + 1),
      restrictSlice (r := r) (MultilinearPoly.pureDegreePart n s F) ∈ Edeg n r s := by
    intro s hs
    have hsm : s ≤ maxDeg n r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    exact YoungBasis.restrictSlice_mem_Edeg_of_harmonic_pureDegree hr hrn _
      (harmonicOp_pureDegreePart' s F hFh) (fun S hS => by simp [MultilinearPoly.pureDegreePart_coeff, hS])
      (by simpa [maxDeg] using hsm)
  have hdecomp : f = fun S => ∑ t ∈ Finset.range (maxDeg n r + 1),
      restrictSlice (r := r) (MultilinearPoly.pureDegreePart n t F) S := by
    have h1 := scaleByCard_eq_sum_pureDegreePart 1 F _ hFd
    have h2 : MultilinearPoly.scaleByCard 1 F = F := by ext S; simp
    rw [h2] at h1
    have h3 : restrictSlice (r := r) F = f := restrictSlice_toMultilinearPoly_harmonicExtension f
    have h4 : restrictSlice (r := r) F = restrictSlice (r := r)
        (∑ s ∈ Finset.range (maxDeg n r + 1), (1:ℝ) ^ s • MultilinearPoly.pureDegreePart n s F) := congrArg _ h1
    rw [← h3]
    funext S
    rw [h4]
    simp [map_sum, Finset.sum_apply]
  have hproj : ∀ s ∈ Finset.range (maxDeg n r + 1), degreeProj (m := n) (k := r) s f =
      restrictSlice (r := r) (MultilinearPoly.pureDegreePart n s F) := by
    intro s hs
    have hsm : s ≤ maxDeg n r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hs)
    rw [hdecomp, degreeProj_sum_fun]
    funext S
    rw [Finset.sum_congr rfl (fun t ht => congrFun (YoungBasis.degreeProj_eq_ite_of_mem_Edeg hr hrn s t
      hsm (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht)) _ (hFs t ht)) S)]
    rw [Finset.sum_eq_single s (fun t _ hts => by simp [Ne.symm hts]) (fun h => absurd hs h)]
    simp
  have hheat : heatOp ρ f = restrictSlice (r := r) (MultilinearPoly.scaleByCard ρ F) := by
    funext S
    rw [scaleByCard_eq_sum_pureDegreePart ρ F _ hFd]
    simp only [heatOp, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun s hs => by rw [hproj s hs]
  have hG := harmonicExtension_restrictSlice_eq_eval hrn.le (MultilinearPoly.scaleByCard ρ F)
    (harmonicOp_scaleByCard ρ F hFh) (hasDegreeAtMost_scaleByCard ρ F _ hFd)
  rw [hheat, hG, toMultilinearPoly_eval_eq]

end

end

end

end Invariance.FKMW
