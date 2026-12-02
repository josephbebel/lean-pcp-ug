import Slice.Harmonic.Extension.Linear
import Slice.Harmonic.Polynomial.Dimension

/-!
# Spectral decomposition of the harmonic extension

The harmonic extension is additive over the degree decomposition
`f = ∑_s degreeProj s f`, the eigenspace `Edeg n r s` has the same dimension as the space of
harmonic polynomials of pure degree `s`, and the harmonic extension of a constant is constant.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice
open Boolean

open scoped BigOperators

noncomputable section

/-! ### Dimension matching for Dunkl's theorem

For `1 ≤ s ≤ maxDeg n r` with `2s ≤ n`, both spaces have dimension `C(n,s) - C(n,s-1)`:
- dim(Edeg n r s) by `finrank_Edeg_general_spectral`;
- dim(harmonic ∩ pureDegree s) by `finrank_harmonic_pureDegree`.
-/

/-- For `1 ≤ s ≤ maxDeg n r`, `0 < r < n` and `2s ≤ n`, the dimension of the eigenspace
`Edeg n r s` equals the dimension of the harmonic polynomials of pure degree `s`. -/
lemma finrank_Edeg_eq_finrank_harmonic_pureDegree (s : ℕ) (hs : 1 ≤ s)
    (hr : 0 < r) (hrn : r < n) (hs_le : s ≤ maxDeg n r) (h2s : 2 * s ≤ n) :
    Module.finrank ℝ (Slice.Fourier.Edeg n r s) =
      Module.finrank ℝ ↥(MultilinearPoly.harmonicSubmodule n ⊓
                          MultilinearPoly.pureDegreeSubmodule n s) := by
  -- Edeg dimension from spectral theory
  have h_Edeg := finrank_Edeg_general_spectral n r s hr hrn hs_le
  -- harmonic ∩ pureDegree dimension from rank-nullity
  have h_harm := finrank_harmonic_pureDegree hs h2s
  -- Both equal C(n,s) - C(n,s-1).
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hs)
  simp only at h_Edeg h_harm
  rw [h_Edeg, h_harm]
  simp only [Nat.add_sub_cancel]

/-! ### Spectral decomposition -/

open Slice.Fourier in
/-- Spectral decomposition of harmonicExtension: for `0 < r < n`,
`harmonicExtension f = ∑_{s=0}^{maxDeg} harmonicExtension (degreeProj s f)`, from
`f = ∑_s degreeProj s f` (`degreeProj_complete`) and linearity of the extension. -/
lemma harmonicExtension_spectral_decomp (hr : 0 < r) (hrn : r < n) (f : Slice n r → ℝ) :
    harmonicExtension f = fun x =>
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        harmonicExtension (degreeProj s f) x := by
  have hf_decomp := degreeProj_complete hr hrn f
  have hf_eq : f = ∑ s ∈ Finset.range (maxDeg n r + 1), degreeProj s f := by
    ext S
    simp only [Finset.sum_apply]
    exact congrFun hf_decomp S
  conv_lhs => rw [hf_eq]
  rw [harmonicExtension_sum (n := n) (r := r) (Nat.le_of_lt hrn)]
  funext x
  simp only [Finset.sum_apply]

/-- The pointwise sum of a finite family of functions equals their sum as functions. -/
lemma sum_apply_eq_apply_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → (Fin n → ℝ) → ℝ) :
    (fun x => ∑ i ∈ s, F i x) = (∑ i ∈ s, F i) := by
  funext x
  simp only [Finset.sum_apply]

open Slice.Fourier in
/-- For `0 < r < n`, `toMultilinearPoly (harmonicExtension f)` is the sum over `s` of
`toMultilinearPoly (harmonicExtension (degreeProj s f))`. -/
lemma toMultilinearPoly_harmonicExtension_spectral (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    toMultilinearPoly (harmonicExtension f) =
      ∑ s ∈ Finset.range (maxDeg n r + 1),
        toMultilinearPoly (harmonicExtension (degreeProj s f)) := by
  have h := harmonicExtension_spectral_decomp hr hrn f
  conv_lhs => rw [h]
  rw [sum_apply_eq_apply_sum]
  rw [toMultilinearPoly_sum]

/-! ### Constant functions -/

/-- A constant function c on the slice has the constant function as its harmonic extension. -/
lemma isHarmonicExtension_const (c : ℝ) :
    IsHarmonicExtension (fun _ : Slice n r => c) (fun _ : Fin n → ℝ => c) where
  agree_on_slice := fun _ => rfl
  multilinear := fun _ _ t => by ring
  harmonic := fun _ => by simp
  degree_le := by
    -- The constant polynomial with coefficient `c` at `∅`.
    let p : MultilinearPoly n := ⟨fun S => if S = ∅ then c else 0⟩
    refine ⟨p, ?_, ?_⟩
    · -- Degree bound: p has degree 0 ≤ min r (n - r)
      intro S hS
      simp only [p]
      have hne : S ≠ ∅ := by
        intro heq; subst heq; simp at hS
      simp [hne]
    · -- Evaluation: p.eval x = c
      intro x
      simp only [MultilinearPoly.eval, p]
      -- Only the ∅ term contributes
      have h1 : ∑ S : Finset (Fin n), (if S = ∅ then c else 0) * ∏ i ∈ S, x i =
          c * 1 + ∑ S ∈ Finset.univ.erase ∅, (if S = ∅ then c else 0) * ∏ i ∈ S, x i := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
        simp only [↓reduceIte, Finset.prod_empty]
      have h2 : ∑ S ∈ Finset.univ.erase ∅, (if S = ∅ then c else 0) * ∏ i ∈ S, x i = 0 := by
        apply Finset.sum_eq_zero
        intro S hS
        have hne : S ≠ ∅ := Finset.ne_of_mem_erase hS
        simp [hne]
      calc ∑ S : Finset (Fin n), (if S = ∅ then c else 0) * ∏ i ∈ S, x i
          = c * 1 + ∑ S ∈ Finset.univ.erase ∅, (if S = ∅ then c else 0) * ∏ i ∈ S, x i := h1
        _ = c * 1 + 0 := by rw [h2]
        _ = c := by ring

/-- For `r ≤ n`, the harmonic extension of a constant function is that constant. -/
lemma harmonicExtension_const (hrn : r ≤ n) (c : ℝ) :
    harmonicExtension (fun _ : Slice n r => c) = fun _ => c := by
  have hext := harmonicExtension_spec (fun _ : Slice n r => c)
  have hconst := isHarmonicExtension_const (n := n) (r := r) c
  exact harmonicExtension_unique (n := n) (r := r) hrn _ _ _ hext hconst

/-- The Möbius inversion sum for non-empty sets: ∑_{T⊆U} (-1)^(|U|-|T|) = 0 for |U| > 0. -/
lemma moebiusSum_eq_zero_of_nonempty {n : ℕ} (U : Finset (Fin n)) (hU : U.Nonempty) :
    ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card) = 0 := by
  classical
  -- (-1)^(|U|-|T|) = (-1)^|U| * (-1)^|T|, and ∑_{T⊆U} (-1)^|T| = 0 for U nonempty.
  have key : ∀ T ∈ U.powerset, ((-1 : ℝ) ^ (U.card - T.card)) = (-1) ^ U.card * (-1) ^ T.card := by
    intro T hT
    have hle : T.card ≤ U.card := Finset.card_le_card (Finset.mem_powerset.mp hT)
    have h1 : ((-1 : ℝ) ^ (U.card - T.card)) * ((-1) ^ T.card) = (-1) ^ U.card := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    calc ((-1 : ℝ) ^ (U.card - T.card))
        = ((-1) ^ (U.card - T.card)) * 1 := by ring
      _ = ((-1) ^ (U.card - T.card)) * (((-1) ^ T.card) * ((-1) ^ T.card)) := by
          rw [← pow_add, ← two_mul, pow_mul]; simp
      _ = (((-1) ^ (U.card - T.card)) * ((-1) ^ T.card)) * ((-1) ^ T.card) := by ring
      _ = ((-1) ^ U.card) * ((-1) ^ T.card) := by rw [h1]
  -- Use the mathlib lemma for ℤ and cast to ℝ
  have hZ : ∑ T ∈ U.powerset, (-1 : ℤ) ^ T.card = 0 :=
    Finset.sum_powerset_neg_one_pow_card_of_nonempty hU
  have hR : ∑ T ∈ U.powerset, (-1 : ℝ) ^ T.card = 0 := by
    have h1 : ∀ T ∈ U.powerset, (-1 : ℝ) ^ T.card = (((-1 : ℤ) ^ T.card) : ℝ) := by
      intro T _; norm_cast
    have h2 : ∑ T ∈ U.powerset, (-1 : ℝ) ^ T.card =
              ∑ T ∈ U.powerset, (((-1 : ℤ) ^ T.card) : ℝ) := Finset.sum_congr rfl h1
    rw [h2]
    norm_cast
  calc ∑ T ∈ U.powerset, (-1 : ℝ) ^ (U.card - T.card)
      = ∑ T ∈ U.powerset, (-1 : ℝ) ^ U.card * (-1) ^ T.card := Finset.sum_congr rfl key
    _ = (-1 : ℝ) ^ U.card * ∑ T ∈ U.powerset, (-1) ^ T.card := by rw [Finset.mul_sum]
    _ = (-1 : ℝ) ^ U.card * 0 := by rw [hR]
    _ = 0 := by ring

/-- toMultilinearPoly of a constant function has zero coefficients for non-empty sets. -/
lemma toMultilinearPoly_const_coeff_zero {n : ℕ} (c : ℝ) (S : Finset (Fin n)) (hS : S.Nonempty) :
    (toMultilinearPoly (fun _ : Fin n → ℝ => c)).coeff S = 0 := by
  simp only [toMultilinearPoly_coeff]
  calc ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) * c
      = c * ∑ T ∈ S.powerset, (-1 : ℝ) ^ (S.card - T.card) := by
          rw [Finset.mul_sum]; congr 1; ext T; ring
    _ = c * 0 := by rw [moebiusSum_eq_zero_of_nonempty S hS]
    _ = 0 := by ring

end
end Slice
