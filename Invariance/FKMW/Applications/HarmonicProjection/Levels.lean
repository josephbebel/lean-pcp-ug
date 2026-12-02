import Invariance.FKMW.Applications.HarmonicProjection.TailBound
import Slice.Harmonic.Extension.Spectral
import Slice.Harmonic.Extension.Shift
import Slice.Harmonic.Polynomial.OperatorSurjective
import Slice.Harmonic.Equivariant.MonomialCoeff
import Slice.Harmonic.Dunkl.FilmusUniqueness
import Slice.Harmonic.Dunkl.UniquenessPropagation
import Slice.YoungBasis.Basic
import Boolean.Cube.Parseval

/-!
# Cube levels of harmonic extensions

Facts about the `μ_p` Fourier expansion of harmonic extensions, used in the proof of Corollary 4.4
of Filmus–Kindler–Mossel–Wimmer (`harmonic_projection_corollary`).

* `stdCoeffPoly p P`: the coefficients of a multilinear polynomial `P` in the standardized basis
  `∏_{i∈A} (x_i - p)/√(p(1-p))`.  They are the `μ_p` Fourier coefficients of `P` on the cube
  (`cubeFourierCoeff_eval_ind`), and the `𝒢_p` mean of `P` is the empty coefficient
  (`gaussianMeanP_eval_eq_cubeMeanP`), so means agree on both endpoints.
* `hasPureDegree_harmonicExtension_degreeProj`: the harmonic extension of `f^{=s}` is homogeneous
  of degree `s` (only monomials of size `s`).
* `cubeFourierCoeff_harmonicExtension_eq_degreeProj`: the `μ_p` Fourier coefficient of the harmonic
  extension `f̃` at `A` only sees `f^{=|A|}`; i.e. the cube level-`ℓ` part of `f̃` is the harmonic
  extension of the slice degree-`ℓ` part.  The proof uses translation invariance of harmonic
  polynomials (`x ↦ x + p·1`), which turns monomial coefficients into `μ_p` Fourier coefficients
  up to the factor `√(p(1-p))^{|A|}`.
-/

open Finset

namespace Invariance.FKMW

section

namespace Applications
open Boolean Slice Probability

open scoped BigOperators

noncomputable section

section Std

variable {n : ℕ}

/-- Coefficients of `P` in the standardized basis: `(stdCoeffPoly p P).eval z = P(√(p(1-p)) z + p)`. -/
def stdCoeffPoly (p : ℝ) (P : MultilinearPoly n) : MultilinearPoly n :=
  MultilinearPoly.scaleByCard (Real.sqrt (p * (1 - p))) (shiftPoly p P)

lemma eval_stdCoeffPoly (p : ℝ) (P : MultilinearPoly n) (z : Fin n → ℝ) :
    (stdCoeffPoly p P).eval z = P.eval (fun i => Real.sqrt (p * (1 - p)) * z i + p) := by
  rw [stdCoeffPoly, MultilinearPoly.eval_scaleByCard, eval_shiftPoly]

lemma eval_ind_eq_sum_stdCoeffPoly (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (P : MultilinearPoly n) (x : Fin n → Bool) :
    P.eval (fun i => if x i then 1 else 0) =
      ∑ B : Finset (Fin n), (stdCoeffPoly p P).coeff B *
        Boolean.MultilinearPoly.cubeCharacter n p B x := by
  classical
  have hp1p_pos : 0 < p * (1 - p) := mul_pos hp_pos (by linarith)
  set c : ℝ := Real.sqrt (p * (1 - p)) with hc
  have hc_ne : c ≠ 0 := Real.sqrt_ne_zero'.mpr hp1p_pos
  have : P.eval (fun i => if x i then 1 else 0) =
      (stdCoeffPoly p P).eval (fun i => ((if x i then 1 else 0) - p) / c) := by
    rw [eval_stdCoeffPoly]
    congr 1
    funext i
    rw [← hc]
    field_simp
    ring
  rw [this]
  simp [MultilinearPoly.eval, Boolean.MultilinearPoly.cubeCharacter, hc]

/-- The `μ_p` Fourier coefficients of a multilinear polynomial are its standardized coefficients. -/
lemma cubeFourierCoeff_eval_ind (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (P : MultilinearPoly n) (A : Finset (Fin n)) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p (fun x => P.eval (fun i => if x i then 1 else 0)) A =
      (stdCoeffPoly p P).coeff A := by
  classical
  have h := Boolean.MultilinearPoly.cubeFourierCoeff_sum_cubeCharacter n p hp_pos hp_lt_one
    (Finset.univ : Finset (Finset (Fin n))) (fun B => (stdCoeffPoly p P).coeff B) A
  have e : (fun x : Fin n → Bool => P.eval (fun i => if x i then 1 else 0)) =
      fun x => ∑ B ∈ (Finset.univ : Finset (Finset (Fin n))), (stdCoeffPoly p P).coeff B *
        Boolean.MultilinearPoly.cubeCharacter n p B x := by
    funext x; exact eval_ind_eq_sum_stdCoeffPoly p hp_pos hp_lt_one P x
  rw [e, h]
  simp

/-- The `μ_p` mean is the empty Fourier coefficient. -/
lemma cubeMeanP_eq_cubeFourierCoeff_empty (p : ℝ) (G : (Fin n → Bool) → ℝ) :
    cubeMeanP n p G = Boolean.MultilinearPoly.cubeFourierCoeff n p G ∅ := by
  unfold cubeMeanP Boolean.MultilinearPoly.cubeFourierCoeff Boolean.MultilinearPoly.cubeInner
    Boolean.MultilinearPoly.cubeWeight Boolean.MultilinearPoly.cubeCharacter
  simp

/-- The `𝒢_p` mean of a multilinear polynomial is its empty standardized coefficient. -/
lemma gaussianMeanP_eval_eq_stdCoeff_empty (p : ℝ) (P : MultilinearPoly n) :
    gaussianMeanP n p P.eval = (stdCoeffPoly p P).coeff ∅ := by
  classical
  have h1 : gaussianMeanP n p P.eval =
      Gaussian.gaussianMean n (fun z => ((stdCoeffPoly p P).eval (fun i => 1 * z i)) *
        ((MultilinearPoly.const n 1).eval (fun i => 1 * z i))) := by
    unfold gaussianMeanP
    congr 1
    funext z
    have hc : (MultilinearPoly.const n 1).eval (fun i => 1 * z i) = 1 := by
      simp [MultilinearPoly.const, MultilinearPoly.eval]
    rw [hc, mul_one, eval_stdCoeffPoly]
    congr 1
    funext i
    ring
  rw [h1, MultilinearPoly.gaussianMean_eval_mul_smul_const]
  rw [Fintype.sum_eq_single ∅]
  · simp [MultilinearPoly.const]
  · intro S hS
    simp [MultilinearPoly.const, hS]

/-- `E_{𝒢_p}[P] = E_{μ_p}[P]` for every multilinear polynomial. -/
lemma gaussianMeanP_eval_eq_cubeMeanP (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (P : MultilinearPoly n) :
    gaussianMeanP n p P.eval = cubeMeanP n p (fun x => P.eval (fun i => if x i then 1 else 0)) := by
  rw [gaussianMeanP_eval_eq_stdCoeff_empty, cubeMeanP_eq_cubeFourierCoeff_empty,
    cubeFourierCoeff_eval_ind p hp_pos hp_lt_one]

/-- Translation-invariant polynomials have standardized coefficients `√(p(1-p))^{|A|} · coeff`. -/
lemma stdCoeffPoly_coeff_of_shift_invariant (p : ℝ) (P : MultilinearPoly n)
    (hP : ∀ x : Fin n → ℝ, P.eval (fun i => x i + p) = P.eval x) (A : Finset (Fin n)) :
    (stdCoeffPoly p P).coeff A = Real.sqrt (p * (1 - p)) ^ A.card * P.coeff A := by
  have hshift : shiftPoly p P = P := by
    have h1 : (shiftPoly p P).eval = P.eval := by
      funext x; rw [eval_shiftPoly, hP]
    rw [← toMultilinearPoly_eval_eq (shiftPoly p P), h1, toMultilinearPoly_eval_eq]
  simp [stdCoeffPoly, hshift]

end Std

section Levels

variable {n r : ℕ}

lemma harmonicExtension_eval_toMultilinearPoly (f : Slice n r → ℝ) (x : Fin n → ℝ) :
    (toMultilinearPoly (harmonicExtension f)).eval x = harmonicExtension f x :=
  toMultilinearPoly_eval_eq_of_multilinear (harmonicExtension_spec f).multilinear x

/-- `μ_p` Fourier coefficients of a harmonic extension are `√(p(1-p))^{|A|}` times its monomial
coefficients. -/
lemma cubeFourierCoeff_harmonicExtension (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (f : Slice n r → ℝ) (A : Finset (Fin n)) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) A =
      Real.sqrt (p * (1 - p)) ^ A.card * (toMultilinearPoly (harmonicExtension f)).coeff A := by
  set P := toMultilinearPoly (harmonicExtension f)
  have hPe := harmonicExtension_eval_toMultilinearPoly f
  have e : (fun x : Fin n → Bool => harmonicExtension f (fun i => if x i then 1 else 0)) =
      fun x => P.eval (fun i => if x i then 1 else 0) := by
    funext x; rw [hPe]
  rw [e, cubeFourierCoeff_eval_ind p hp_pos hp_lt_one]
  apply stdCoeffPoly_coeff_of_shift_invariant
  intro x
  rw [hPe, hPe]
  exact _root_.Slice.MultilinearPoly.harmonicExtension_shift_invariant f x p

/-- **Homogeneity.** The harmonic extension of `f^{=s}` has only monomials of size exactly `s`. -/
lemma hasPureDegree_harmonicExtension_degreeProj (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) (s : ℕ) (hs : s ≤ maxDeg n r) :
    _root_.Slice.MultilinearPoly.hasPureDegree (toMultilinearPoly (harmonicExtension (degreeProj s f))) s := by
  classical
  set u := degreeProj (m := n) (k := r) s f with hu
  set P := toMultilinearPoly (harmonicExtension u) with hP
  have hPe : ∀ x, P.eval x = harmonicExtension u x := harmonicExtension_eval_toMultilinearPoly u
  have hdeg : P.hasDegreeAtMost s := harmonicExtension_degreeProj_hasDegreeAtMost hr hrn f s hs
  have hharm : _root_.Slice.MultilinearPoly.harmonicOp P = 0 :=
    _root_.Slice.harmonicOp_eq_zero_of_isHarmonicFn_of_eval_eq P (harmonicExtension u) hPe
      (harmonicExtension_spec u).harmonic
  -- each homogeneous part is harmonic
  have hQharm : ∀ t, _root_.Slice.MultilinearPoly.harmonicOp
      (_root_.Slice.MultilinearPoly.pureDegreePart n t P) = 0 := by
    intro t
    rcases Nat.eq_zero_or_pos t with ht | ht
    · subst ht
      have hmem := _root_.Slice.MultilinearPoly.pureDegreePart_mem_pureDegreeSubmodule n 0 P
      rw [← _root_.Slice.MultilinearPoly.harmonic_pureDegree_zero n] at hmem
      exact hmem.1
    · exact _root_.Slice.MultilinearPoly.harmonicOp_pureDegreePart_eq_zero ht P hharm
  -- `P` is the sum of its homogeneous parts of degree `≤ s`
  have hPsum : P = ∑ t ∈ Finset.range (s + 1), _root_.Slice.MultilinearPoly.pureDegreePart n t P := by
    ext S
    rw [_root_.Slice.MultilinearPoly.coeff_sum]
    simp only [_root_.Slice.MultilinearPoly.pureDegreePart_coeff]
    rw [Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hdeg S (by simp at h; omega)
  have hslice : restrictSlice (n := n) (r := r) P = u := by
    funext S
    show P.eval (indicatorVec S.1) = u S
    rw [hPe]
    exact harmonicExtension_slice_eq u S
  intro S hS
  by_cases hlt : s < S.card
  · exact hdeg S hlt
  have ht : S.card < s := lt_of_le_of_ne (not_lt.mp hlt) hS
  set t := S.card with ht_def
  have htmax : t ≤ maxDeg n r := by omega
  have hmemE : ∀ t' ≤ maxDeg n r, restrictSlice (n := n) (r := r)
      (_root_.Slice.MultilinearPoly.pureDegreePart n t' P) ∈ _root_.Slice.Fourier.Edeg n r t' := by
    intro t' ht'
    exact YoungBasis.restrictSlice_mem_Edeg_of_harmonic_pureDegree hr hrn _ (hQharm t')
      (_root_.Slice.MultilinearPoly.pureDegreePart_mem_pureDegreeSubmodule n t' P) (by simpa [maxDeg] using ht')
  have hdecomp : u = ∑ t' ∈ Finset.range (s + 1),
      restrictSlice (n := n) (r := r) (_root_.Slice.MultilinearPoly.pureDegreePart n t' P) := by
    rw [← hslice]
    conv_lhs => rw [hPsum]
    rw [map_sum]
  have h0 : degreeProj (m := n) (k := r) t u = 0 := by
    rw [hu, _root_.Slice.degreeProj_eq_ite_of_mem_Edeg hr hrn htmax hs _
      (_root_.Slice.SpectralUtils.degreeProj_mem_Edeg hr hrn s hs f)]
    simp [ht.ne]
  have h1 : degreeProj (m := n) (k := r) t u =
      restrictSlice (n := n) (r := r) (_root_.Slice.MultilinearPoly.pureDegreePart n t P) := by
    rw [hdecomp, degreeProj_map_sum, Finset.sum_eq_single t]
    · rw [_root_.Slice.degreeProj_eq_ite_of_mem_Edeg hr hrn htmax htmax _ (hmemE t htmax)]
      simp
    · intro t' ht' hne
      have ht'max : t' ≤ maxDeg n r := by simp at ht'; omega
      rw [_root_.Slice.degreeProj_eq_ite_of_mem_Edeg hr hrn htmax ht'max _ (hmemE t' ht'max)]
      simp [Ne.symm hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hQ0 : _root_.Slice.MultilinearPoly.pureDegreePart n t P = 0 :=
    FilmusUniqueness.restrictSlice_eq_zero_of_harmonic_degreeLe hrn.le
      (by simpa [maxDeg] using htmax) _ (hQharm t)
      (_root_.Slice.MultilinearPoly.hasDegreeAtMost_of_mem_pureDegreeSubmodule n t _
        (_root_.Slice.MultilinearPoly.pureDegreePart_mem_pureDegreeSubmodule n t P))
      (by rw [← h1, h0])
  have := congrArg (fun q : MultilinearPoly n => q.coeff S) hQ0
  have h2 : S.card = t → P.coeff S = 0 := by simpa using this
  exact h2 ht_def.symm

/-- The harmonic extension of `f^{=s}` has no `μ_p` Fourier mass off level `s`. -/
lemma cubeFourierCoeff_harmonicExtension_degreeProj_eq_zero (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (f : Slice n r → ℝ) (s : ℕ)
    (A : Finset (Fin n)) (hA : A.card ≠ s) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p
      (fun x => harmonicExtension (degreeProj (m := n) (k := r) s f)
        (fun i => if x i then 1 else 0)) A = 0 := by
  by_cases hs : s ≤ maxDeg n r
  · rw [cubeFourierCoeff_harmonicExtension p hp_pos hp_lt_one,
      hasPureDegree_harmonicExtension_degreeProj hr hrn f s hs A hA, mul_zero]
  · rw [_root_.Slice.SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn s (not_le.mp hs) f,
      harmonicExtension_zero hrn.le]
    simp [Boolean.MultilinearPoly.cubeFourierCoeff, Boolean.MultilinearPoly.cubeInner]

/-- **The cube level-`|A|` part of `f̃` is the harmonic extension of `f^{=|A|}`:** the `μ_p`
Fourier coefficient of the harmonic extension of `f` at `A` equals that of the harmonic extension
of `f^{=|A|}`. -/
lemma cubeFourierCoeff_harmonicExtension_eq_degreeProj (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (f : Slice n r → ℝ) (A : Finset (Fin n)) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) A =
      Boolean.MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension (degreeProj (m := n) (k := r) A.card f)
          (fun i => if x i then 1 else 0)) A := by
  classical
  have hdec := harmonicExtension_spectral_decomp hr hrn f
  have e : (fun x : Fin n → Bool => harmonicExtension f (fun i => if x i then 1 else 0)) =
      fun x => ∑ s ∈ Finset.range (maxDeg n r + 1),
        harmonicExtension (degreeProj (m := n) (k := r) s f) (fun i => if x i then 1 else 0) := by
    funext x; rw [hdec]
  rw [e, Boolean.MultilinearPoly.cubeFourierCoeff_sum_left]
  by_cases hA : A.card ≤ maxDeg n r
  · rw [Finset.sum_eq_single A.card]
    · intro s _ hne
      exact cubeFourierCoeff_harmonicExtension_degreeProj_eq_zero hr hrn p hp_pos hp_lt_one f s A
        (Ne.symm hne)
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Finset.sum_eq_zero, _root_.Slice.SpectralUtils.degreeProj_eq_zero_of_gt_maxDeg hr hrn _
      (not_le.mp hA) f, harmonicExtension_zero hrn.le]
    · simp [Boolean.MultilinearPoly.cubeFourierCoeff, Boolean.MultilinearPoly.cubeInner]
    · intro s hs
      have : s ≤ maxDeg n r := by simp at hs; omega
      exact cubeFourierCoeff_harmonicExtension_degreeProj_eq_zero hr hrn p hp_pos hp_lt_one f s A
        (by omega)

/-- Spectral damping on the slice acts levelwise on the `μ_p` Fourier coefficients of `f̃`. -/
lemma cubeFourierCoeff_harmonicExtension_dampOp (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (c : ℕ → ℝ) (f : Slice n r → ℝ)
    (A : Finset (Fin n)) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension (Invariance.FKMW.dampOp c f) (fun i => if x i then 1 else 0)) A =
      c A.card * Boolean.MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) A := by
  rw [cubeFourierCoeff_harmonicExtension_eq_degreeProj hr hrn p hp_pos hp_lt_one
      (Invariance.FKMW.dampOp c f),
    cubeFourierCoeff_harmonicExtension_eq_degreeProj hr hrn p hp_pos hp_lt_one f,
    degreeProj_dampOp_all hr hrn c f]
  have e : (fun S => c A.card * degreeProj (m := n) (k := r) A.card f S) =
      c A.card • degreeProj (m := n) (k := r) A.card f := rfl
  rw [e, harmonicExtension_smul hrn.le]
  exact Boolean.MultilinearPoly.cubeFourierCoeff_smul n p (c A.card) _ A

lemma cubeFourierCoeff_const_empty (p : ℝ) (a : ℝ) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p (fun _ => a) ∅ = a := by
  rw [← cubeMeanP_eq_cubeFourierCoeff_empty]
  have h := cubeMeanP_const_one n p
  unfold cubeMeanP at h ⊢
  simp only [one_mul] at h
  rw [← Finset.mul_sum, h, mul_one]

/-- `E_{μ_p}[f̃] = E_ν[f]`: the empty `μ_p` Fourier coefficient of `f̃` is the slice average. -/
lemma cubeFourierCoeff_harmonicExtension_empty (hr : 0 < r) (hrn : r < n)
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (f : Slice n r → ℝ) :
    Boolean.MultilinearPoly.cubeFourierCoeff n p
        (fun x => harmonicExtension f (fun i => if x i then 1 else 0)) ∅ = avg f := by
  rw [cubeFourierCoeff_harmonicExtension_eq_degreeProj hr hrn p hp_pos hp_lt_one f,
    Finset.card_empty, _root_.Slice.SpectralUtils.degreeProj_zero_eq_avg hr hrn f,
    harmonicExtension_const hrn.le]
  exact cubeFourierCoeff_const_empty p _

end Levels



end

end Applications

end

end Invariance.FKMW
