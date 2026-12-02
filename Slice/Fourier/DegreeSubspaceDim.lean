import Slice.Fourier.Eigenspaces

/-!
# The degree-zero subspace

The set `monomialSet m k d` of degree-`d` monomials, the description of
`degreeSubspace m k 0` as the span of the constant function `1`, and
`finrank (degreeSubspace m k 0) = 1` for `0 < k < m` (`finrank_degreeSubspace_zero`).
-/

noncomputable section

namespace Slice.Fourier

open scoped BigOperators

variable {n m : ℕ} [DecidableEq (Fin n)]


/-- The set of degree-`d` monomials `monomial I`, `|I| = d`, on `Slice m k`. -/
def monomialSet (m k d : ℕ) : Set (Slice m k → ℝ) :=
  { f | ∃ I : Finset (Fin m), I.card = d ∧ f = monomial I }

/-- `monomialSet m k d` is the image of the `d`-subsets under `monomial`. -/
lemma monomialSet_eq_image (m k d : ℕ) :
    monomialSet m k d = (fun I => monomial I) '' { I : Finset (Fin m) | I.card = d } := by
  ext f
  simp only [monomialSet, Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · intro ⟨I, hI_card, hf⟩
    exact ⟨I, hI_card, hf.symm⟩
  · intro ⟨I, hI_card, hf⟩
    exact ⟨I, hI_card, hf.symm⟩

/-- The monomial of the empty set is the constant 1 function. -/
lemma monomial_empty (m k : ℕ) : monomial (∅ : Finset (Fin m)) = (fun _ : Slice m k => (1 : ℝ)) := by
  ext S
  simp only [monomial, Finset.prod_empty]

/-- The only degree-zero monomial is the constant function `1`. -/
lemma monomialSet_zero (m k : ℕ) : monomialSet m k 0 = {fun _ : Slice m k => (1 : ℝ)} := by
  ext f
  simp only [monomialSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro ⟨I, hI_card, hf⟩
    rw [Finset.card_eq_zero] at hI_card
    rw [hf, hI_card, monomial_empty]
  · intro hf
    exact ⟨∅, Finset.card_empty, by rw [hf, monomial_empty]⟩

/-- The degree-0 subspace is spanned by the constant 1 function. -/
lemma degreeSubspace_zero_eq (m k : ℕ) :
    degreeSubspace m k 0 = Submodule.span ℝ {fun _ : Slice m k => (1 : ℝ)} := by
  unfold degreeSubspace
  congr 1
  exact monomialSet_zero m k

/-- The constant 1 function is nonzero. -/
lemma one_fun_ne_zero (m k : ℕ) [Nonempty (Slice m k)] :
    (fun _ : Slice m k => (1 : ℝ)) ≠ 0 := by
  intro h
  have : (1 : ℝ) = 0 := congrFun h (Classical.arbitrary _)
  norm_num at this

/-- `baseSet m k = {0, …, k-1}` has `k` elements when `k < m`. -/
lemma baseSet_card (m k : ℕ) (_hk : 0 < k) (hkm : k < m) : (baseSet m k).card = k := by
  unfold baseSet
  have h : (Finset.univ : Finset (Fin m)).filter (fun x => x.val < k) =
      Finset.Iio ⟨k, hkm⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
  rw [h, Fin.card_Iio]

/-- `finrank (degreeSubspace m k 0) = 1` for `0 < k < m`. -/
lemma finrank_degreeSubspace_zero (m k : ℕ) (hk : 0 < k) (hkm : k < m) :
    Module.finrank ℝ (degreeSubspace m k 0) = 1 := by
  have : Nonempty (Slice m k) := ⟨⟨baseSet m k, baseSet_card m k hk hkm⟩⟩
  rw [degreeSubspace_zero_eq]
  exact finrank_span_singleton (one_fun_ne_zero m k)


end Slice.Fourier
