import Slice.Harmonic.Extension.Spectral

/-!
# Spectral layers and the polynomial filtration

Relates the eigenspaces `Edeg n r d` of the Johnson walk to the layers of the polynomial
filtration `polyFilt` on the slice, shows that restricting a cube polynomial of degree `≤ d`
lands in `polyFilt n r d`, and proves the degree-0 case of Dunkl's theorem.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice
open Boolean

open scoped BigOperators

noncomputable section

/-! ### Degree projections and eigenspaces -/

/-- For `0 < r < n` and `s ≤ maxDeg n r`, `degreeProj s f` lies in the s-th eigenspace
`Edeg n r s` of the Johnson walk. -/
lemma degreeProj_mem_Edeg (hr : 0 < r) (hrn : r < n) (s : ℕ) (hs : s ≤ maxDeg n r)
    (f : Slice n r → ℝ) : degreeProj s f ∈ _root_.Slice.Fourier.Edeg n r s :=
  (degreeProj_as_projection hr hrn hs f).1

/-! ### Relating spectral layers and polynomial filtration -/

/-- The `d`-th layer `polyLayer n m d` of the polynomial filtration lies in `polyFilt n m d`. -/
lemma polyLayer_le_polyFilt (n m d : ℕ) :
    polyLayer n m d ≤ Slice.Fourier.polyFilt n m d := by
  classical
  intro f hf
  have hfE : (sliceEuclideanEquiv n m) f ∈ polyLayerEuclidean n m d := by
    simpa [polyLayer] using hf
  have hleE : polyLayerEuclidean n m d ≤ polyFiltEuclidean n m d := by
    by_cases h0 : d = 0
    · subst h0
      simp [polyLayerEuclidean, polyFiltEuclidean]
    ·
      -- polyLayerEuclidean d = polyFiltEuclidean d ⊓ (polyFiltEuclidean (d-1))ᗮ
      have h_layer := polyLayerEuclidean_eq_inf n m d h0
      simp [h_layer]
  have hfPfE : (sliceEuclideanEquiv n m) f ∈ polyFiltEuclidean n m d := hleE hfE
  rcases Submodule.mem_map.mp hfPfE with ⟨g, hg, hgf⟩
  have : g = f := (sliceEuclideanEquiv n m).injective hgf
  simpa [this] using hg

/-- For `0 < m < n` and `d ≤ maxDeg n m`, the `d`-th eigenspace `Edeg n m d` of the Johnson walk
equals the `d`-th layer `polyLayer n m d` of the polynomial filtration. The layer lies in the
eigenspace (`polyLayer_le_Edeg`) and both have dimension `mult_J n d`. -/
lemma Edeg_eq_polyLayer (n m d : ℕ)
    (hm0 : 0 < m) (hmn : m < n) (hd : d ≤ maxDeg n m) :
    Slice.Fourier.Edeg n m d = polyLayer n m d := by
  classical
  have hdimE : Module.finrank ℝ (Slice.Fourier.Edeg n m d) = mult_J n d := by
    have h := (finrank_Edeg_general_spectral (m := n) (k := m) (d := d) hm0 hmn hd)
    cases d with
    | zero =>
        simpa [mult_J] using h
    | succ d' =>
        simpa [mult_J] using h
  have hdm : d ≤ m := by
    have : d ≤ min m (n - m) := by
      simpa [maxDeg] using hd
    exact Nat.le_trans this (Nat.min_le_left m (n - m))
  have hsum : d + m ≤ n := by
    have : d ≤ min m (n - m) := by
      simpa [maxDeg] using hd
    have hdnm : d ≤ n - m := Nat.le_trans this (Nat.min_le_right m (n - m))
    exact Nat.add_le_of_le_sub (le_of_lt hmn) hdnm
  have hdimL : Module.finrank ℝ (polyLayer n m d) = mult_J n d :=
    finrank_polyLayer n m d hdm hsum
  have hle : polyLayer n m d ≤ Slice.Fourier.Edeg n m d :=
    polyLayer_le_Edeg n m d hm0 hmn (by simpa [JD, maxDeg] using hd)
  have hdimEq : Module.finrank ℝ (polyLayer n m d) = Module.finrank ℝ (Slice.Fourier.Edeg n m d) := by
    rw [hdimL, hdimE]
  exact (Submodule.eq_of_le_of_finrank_eq hle hdimEq).symm

/-! ### Restriction of cube polynomials to the slice lies in polyFilt -/

/-- The restriction to `Slice n r` of a cube polynomial of degree `≤ d` lies in the span
`indicatorSpanLe n r d` of indicator monomials of size `≤ d`. -/
lemma restrictSlice_mem_indicatorSpanLe_of_hasDegreeAtMost
    (p : MultilinearPoly n) (d : ℕ) (hp : p.hasDegreeAtMost d) :
    restrictSlice (n := n) (r := r) p ∈ indicatorSpanLe n r d := by
  classical
  unfold indicatorSpanLe
  -- Expand p.eval on indicator vectors into indicator monomials.
  have hprod :
      ∀ (I : Finset (Fin n)) (S : Slice n r),
        (∏ i ∈ I, (indicatorVec S.1 i)) = indicatorMonomial (m := n) (k := r) I S := by
    intro I S
    classical
    by_cases hI : I ⊆ S.1
    · have hterm : ∀ i ∈ I, indicatorVec S.1 i = (1 : ℝ) := by
        intro i hi
        have : i ∈ S.1 := hI hi
        simp [indicatorVec, this]
      have hprod1 : (∏ i ∈ I, indicatorVec S.1 i) = (1 : ℝ) := by
        refine Finset.prod_eq_one ?_
        intro i hi
        simpa using hterm i hi
      simp [indicatorMonomial, hI, hprod1]
    · obtain ⟨i, hiI, hiS⟩ := Finset.not_subset.mp hI
      have hzero : indicatorVec S.1 i = (0 : ℝ) := by
        simp [indicatorVec, hiS]
      have hprod0 : (∏ i ∈ I, indicatorVec S.1 i) = (0 : ℝ) := by
        apply Finset.prod_eq_zero hiI
        simpa using hzero
      simp [indicatorMonomial, hI, hprod0]
  -- Restricting p to the slice is a linear combination of indicator monomials.
  have hrewrite :
      (restrictSlice (n := n) (r := r) p : Slice n r → ℝ) =
        ∑ I : Finset (Fin n), (p.coeff I) • (indicatorMonomial (m := n) (k := r) I) := by
    ext S
    simp [restrictSlice, MultilinearPoly.eval, smul_eq_mul, hprod]
  -- The RHS is a sum of terms in the span; terms with I.card > d have zero coefficient.
  rw [hrewrite]
  refine Submodule.sum_mem _ ?_
  intro I _
  by_cases hcard : I.card ≤ d
  · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨I, hcard, rfl⟩
  · have hzero : p.coeff I = 0 := by
      apply hp I
      exact Nat.lt_of_not_ge hcard
    simp [hzero]

/-- The restriction to `Slice n r` of a cube polynomial of degree `≤ d` lies in
`polyFilt n r d`. -/
lemma restrictSlice_mem_polyFilt_of_hasDegreeAtMost_degree
    (p : MultilinearPoly n) (d : ℕ) (hp : p.hasDegreeAtMost d) :
    restrictSlice (n := n) (r := r) p ∈ Slice.Fourier.polyFilt n r d := by
  have hmem : restrictSlice (n := n) (r := r) p ∈ indicatorSpanLe n r d :=
    restrictSlice_mem_indicatorSpanLe_of_hasDegreeAtMost (n := n) (r := r) p d hp
  have hEq : Slice.Fourier.polyFilt n r d = indicatorSpanLe n r d := polyFilt_eq_indicatorSpanLe n r d
  simpa [hEq] using hmem

/-! ### toMultilinearPoly of a polynomial evaluation -/

/-- The multilinear representation of the evaluation map of a multilinear polynomial `p` is `p`
itself. -/
lemma toMultilinearPoly_eval_eq (p : MultilinearPoly n) :
    toMultilinearPoly p.eval = p := by
  classical
  -- Two multilinear polynomials are equal if they agree on all indicator vectors.
  have hzero : toMultilinearPoly p.eval - p = 0 := by
    apply MultilinearPoly.eq_zero_of_eval_indicatorVec_zero
    intro S
    simp [eval_sub, toMultilinearPoly_eval_indicatorVec]
  exact sub_eq_zero.mp hzero

/-- Constant functions have polynomial degree 0. -/
lemma hasDegreeAtMost_const {n : ℕ} (c : ℝ) :
    (toMultilinearPoly (fun _ : Fin n → ℝ => c)).hasDegreeAtMost 0 := by
  intro S hS
  have hne : S.Nonempty := Finset.card_pos.mp (by omega : 0 < S.card)
  exact toMultilinearPoly_const_coeff_zero c S hne

/-- **Dunkl's theorem, s=0 case**: The harmonic extension of a degree-0 component
(constant function) has polynomial degree 0.

degreeProj 0 f is the constant function equal to avg(f), and the harmonic extension
of a constant is constant. -/
lemma harmonicExtension_degreeProj_zero_hasDegreeAtMost (hr : 0 < r) (hrn : r < n)
    (f : Slice n r → ℝ) :
    (toMultilinearPoly (harmonicExtension (degreeProj 0 f))).hasDegreeAtMost 0 := by
  have h_const := proj_onto_constant hr hrn f
  -- degreeProj 0 f is the constant function equal to the average `c` of f.
  let c := (∑ T, f T) / Fintype.card (Slice n r)
  have h_eq : degreeProj 0 f = fun _ => c := h_const
  -- The harmonic extension of a constant is that constant.
  have h_harm : harmonicExtension (degreeProj 0 f) = fun _ => c := by
    rw [h_eq]
    exact harmonicExtension_const (n := n) (r := r) (Nat.le_of_lt hrn) c
  rw [h_harm]
  exact hasDegreeAtMost_const c

end
end Slice
