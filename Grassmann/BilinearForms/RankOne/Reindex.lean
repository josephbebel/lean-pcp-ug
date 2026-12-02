import Grassmann.BilinearForms.RankOne.Factorization

/-!
# Reindexing nonzero rank-one frequencies

Over `F₂`, a nonzero rank-one matrix has a unique factorization `u vᵀ` with both factors
nonzero, since there is no nontrivial scalar rescaling. This file builds the resulting equivalence
`nonzeroOuterEquivRankOne` between pairs of nonzero vectors and nonzero matrices of rank at most
one, used to regroup the rank-one Fourier projection by row rulings (Lemma 2.1 of "Dimension-Free
Stability of Boolean Degree One on Binary Bilinear Forms Graphs").
-/

noncomputable section

namespace Grassmann.BilinearForms
section

/-- Nonzero vectors in the standard binary vector space. -/
abbrev NonzeroVector (n : ℕ) := {v : Fin n → F2 // v ≠ 0}

/-- Nonzero matrix frequencies of rank at most one. -/
abbrev NonzeroRankOneMatrix (p q : ℕ) :=
  {A : MatrixSpace p q // A ≠ 0 ∧ A.rank ≤ 1}

theorem exists_apply_eq_one_of_ne_zero {n : ℕ} {v : Fin n → F2} (hv : v ≠ 0) :
    ∃ i, v i = 1 := by
  have hentry : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    exact h i
  rcases hentry with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rcases f2_eq_zero_or_one (v i) with hzero | hone
  · exact False.elim (hi hzero)
  · exact hone

theorem outerProduct_ne_zero {p q : ℕ} {u : Fin p → F2} {v : Fin q → F2}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    outerProduct u v ≠ 0 := by
  rcases exists_apply_eq_one_of_ne_zero hu with ⟨i, hi⟩
  rcases exists_apply_eq_one_of_ne_zero hv with ⟨j, hj⟩
  intro hzero
  have hij := congrFun (congrFun hzero i) j
  simp [outerProduct, hi, hj] at hij

/-- Nonzero outer-product factorizations are unique over `F₂`. -/
theorem outerProduct_eq_outerProduct_iff {p q : ℕ}
    {u u' : Fin p → F2} {v v' : Fin q → F2}
    (hu : u ≠ 0) (hu' : u' ≠ 0) (hv : v ≠ 0) (hv' : v' ≠ 0) :
    outerProduct u v = outerProduct u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro houter
    rcases exists_apply_eq_one_of_ne_zero hv with ⟨j, hvj⟩
    have hv'j : v' j = 1 := by
      rcases f2_eq_zero_or_one (v' j) with hzero | hone
      · apply False.elim
        apply hu
        funext i
        have hij := congrFun (congrFun houter i) j
        simpa [outerProduct, hvj, hzero] using hij
      · exact hone
    have huu' : u = u' := by
      funext i
      have hij := congrFun (congrFun houter i) j
      simpa [outerProduct, hvj, hv'j] using hij
    rcases exists_apply_eq_one_of_ne_zero hu with ⟨i, hui⟩
    have hvv' : v = v' := by
      funext j'
      have hij := congrFun (congrFun houter i) j'
      rw [huu'] at hui hij
      simpa [outerProduct, hui] using hij
    exact ⟨huu', hvv'⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Equivalence between pairs of nonzero vectors and nonzero rank-at-most-one matrices. -/
def nonzeroOuterEquivRankOne (p q : ℕ) :
    NonzeroVector p × NonzeroVector q ≃ NonzeroRankOneMatrix p q :=
  Equiv.ofBijective
    (fun pair => ⟨outerProduct pair.1.1 pair.2.1,
      outerProduct_ne_zero pair.1.2 pair.2.2,
      rank_outerProduct_le_one pair.1.1 pair.2.1⟩)
    ⟨by
      intro pair pair' hpair
      apply Prod.ext
      · apply Subtype.ext
        exact (outerProduct_eq_outerProduct_iff pair.1.2 pair'.1.2 pair.2.2 pair'.2.2).mp
          (Subtype.ext_iff.mp hpair) |>.1
      · apply Subtype.ext
        exact (outerProduct_eq_outerProduct_iff pair.1.2 pair'.1.2 pair.2.2 pair'.2.2).mp
          (Subtype.ext_iff.mp hpair) |>.2,
    by
      intro A
      rcases exists_outerProduct_eq_of_rank_le_one A.1 A.2.1 A.2.2 with
        ⟨u, v, hu, hv, hA⟩
      refine ⟨(⟨u, hu⟩, ⟨v, hv⟩), ?_⟩
      apply Subtype.ext
      exact hA.symm⟩

@[simp] theorem nonzeroOuterEquivRankOne_apply {p q : ℕ}
    (pair : NonzeroVector p × NonzeroVector q) :
    (nonzeroOuterEquivRankOne p q pair).1 = outerProduct pair.1.1 pair.2.1 := by
  rfl

end
end Grassmann.BilinearForms
