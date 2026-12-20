import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Counting full rank factorizations

A factorization through a space of dimension equal to the rank is
equivalent to a choice of coordinates in the range. Over a finite field
the factorizations are therefore counted by the general linear group.
-/

open Module

namespace LinearMap

variable {K U W V : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
  [AddCommGroup V] [Module K V] [FiniteDimensional K W] [FiniteDimensional K V]

/-- A factorization through a space of dimension equal to the rank
determines an isomorphism from the intermediate space to the range. -/
noncomputable def rankFactorizationsEquiv (f : U →ₗ[K] V)
    (h : finrank K f.range = finrank K W) :
    {p : (W →ₗ[K] V) × (U →ₗ[K] W) // p.1.comp p.2 = f} ≃
      (W ≃ₗ[K] f.range) := by
  have hrange (p : {p : (W →ₗ[K] V) × (U →ₗ[K] W) // p.1.comp p.2 = f}) :
      p.val.1.range = f.range := by
    apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
    · have hp := range_comp_le_range p.val.2 p.val.1
      rwa [p.property] at hp
    · exact (finrank_range_le _).trans_eq h.symm
  let first (p : {p : (W →ₗ[K] V) × (U →ₗ[K] W) // p.1.comp p.2 = f}) :
      W →ₗ[K] f.range :=
    p.val.1.codRestrict f.range (fun x => hrange p ▸ mem_range_self _ x)
  have hsurj (p) : Function.Surjective (first p) := by
    intro y
    have hy : y.val ∈ p.val.1.range := (hrange p).symm ▸ y.property
    obtain ⟨x, hx⟩ := hy
    exact ⟨x, Subtype.ext hx⟩
  let coord (p) : W ≃ₗ[K] f.range :=
    LinearEquiv.ofBijective (first p)
      ⟨(injective_iff_surjective_of_finrank_eq_finrank h.symm).mpr (hsurj p), hsurj p⟩
  let factors (e : W ≃ₗ[K] f.range) :
      {p : (W →ₗ[K] V) × (U →ₗ[K] W) // p.1.comp p.2 = f} :=
    ⟨(f.range.subtype.comp e.toLinearMap, e.symm.toLinearMap.comp f.rangeRestrict), by
      ext x
      change ((e (e.symm (f.rangeRestrict x)) : f.range) : V) = f x
      rw [e.apply_symm_apply]
      rfl⟩
  refine ⟨coord, factors, ?_, ?_⟩
  · intro p
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply LinearMap.ext
      intro x
      apply (coord p).injective
      change coord p ((coord p).symm (f.rangeRestrict x)) = coord p (p.val.2 x)
      rw [LinearEquiv.apply_symm_apply]
      apply Subtype.ext
      exact (congrArg (fun g : U →ₗ[K] V => g x) p.property).symm
  · intro e
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext rfl

end LinearMap

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- Multiplicative rank factorizations are equivalent to coordinate
isomorphisms onto the column space. -/
noncomputable def rankFactorizationsEquiv (A : Matrix m n K) (r : ℕ) (hr : A.rank = r) :
    {p : Matrix m (Fin r) K × Matrix (Fin r) n K // p.1 * p.2 = A} ≃
      ((Fin r → K) ≃ₗ[K] A.mulVecLin.range) := by
  classical
  have hd : finrank K (toLin' A).range = finrank K (Fin r → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact (Matrix.finrank_range_mulVecLin A).trans hr
  let e : Matrix m (Fin r) K × Matrix (Fin r) n K ≃
      (((Fin r → K) →ₗ[K] m → K) × ((n → K) →ₗ[K] Fin r → K)) :=
    toLin'.toEquiv.prodCongr toLin'.toEquiv
  exact (e.subtypeEquiv (fun p => by
    change p.1 * p.2 = A ↔ (toLin' p.1).comp (toLin' p.2) = toLin' A
    rw [← toLin'_mul, toLin'.injective.eq_iff])).trans
      (LinearMap.rankFactorizationsEquiv (toLin' A) hd)

/-- Over a finite field the count of factorizations through the rank
of the given matrix is the cardinality of the corresponding general linear group. -/
theorem natCard_rankFactorizations [Fintype K]
    (A : Matrix m n K) (r : ℕ) (hr : A.rank = r) :
    Nat.card {p : Matrix m (Fin r) K × Matrix (Fin r) n K // p.1 * p.2 = A} =
      ∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) := by
  classical
  rw [Nat.card_congr (rankFactorizationsEquiv A r hr), ← card_GL_field]
  have hd : finrank K (Fin r → K) = finrank K A.mulVecLin.range := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    exact hr.symm.trans (Matrix.finrank_range_mulVecLin A).symm
  let e := LinearEquiv.ofFinrankEq (Fin r → K) A.mulVecLin.range hd
  let shift : ((Fin r → K) ≃ₗ[K] A.mulVecLin.range) ≃
      ((Fin r → K) ≃ₗ[K] (Fin r → K)) :=
    { toFun := fun f => f.trans e.symm
      invFun := fun f => f.trans e
      left_inv := fun f => LinearEquiv.ext fun x => e.apply_symm_apply (f x)
      right_inv := fun f => LinearEquiv.ext fun x => e.symm_apply_apply (f x) }
  exact Nat.card_congr (shift.trans
    ((LinearMap.GeneralLinearGroup.generalLinearEquiv K _).symm.toEquiv.trans
      GeneralLinearGroup.toLin.symm.toEquiv))

omit [Fintype m] [Fintype n] in
/-- Matrix multiplication expands as the sum of matched column and row
outer products. -/
theorem mul_eq_sum_vecMulVec_col_row {ι α : Type*} [Fintype ι] [AddCommMonoid α] [Mul α]
    (B : Matrix m ι α) (C : Matrix ι n α) :
    B * C = ∑ i, vecMulVec (B.col i) (C.row i) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.sum_apply, vecMulVec_apply, col_apply, row_apply]

omit [Fintype m] in
/-- A sum of r outer products has rank at most r. -/
theorem rank_sum_vecMulVec_le {r : ℕ} (u : Fin r → m → K) (v : Fin r → n → K) :
    (∑ i, vecMulVec (u i) (v i)).rank ≤ r := by
  let B : Matrix m (Fin r) K := of (fun j i => u i j)
  let C : Matrix (Fin r) n K := of v
  change (∑ i, vecMulVec (B.col i) (C.row i)).rank ≤ r
  rw [← mul_eq_sum_vecMulVec_col_row]
  exact (rank_mul_le_left B C).trans (B.rank_le_card_width.trans_eq (Fintype.card_fin r))

/-- Reindex a full rank factorization by the ordered pairs of nonzero vectors
whose outer products sum to the given matrix. -/
def rankOneVectorFactorizationsEquiv (A : Matrix m n K) (r : ℕ) (hr : A.rank = r) :
    {v : Fin r → {u : m → K // u ≠ 0} × {w : n → K // w ≠ 0} //
      ∑ i, vecMulVec (v i).1.val (v i).2.val = A} ≃
      {p : Matrix m (Fin r) K × Matrix (Fin r) n K // p.1 * p.2 = A} where
  toFun v := ⟨(of (fun j i => (v.val i).1.val j), of (fun i j => (v.val i).2.val j)), by
    rw [mul_eq_sum_vecMulVec_col_row]
    exact v.property⟩
  invFun p := by
    have hleft : LinearIndependent K p.val.1.col := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, rank_eq_finrank_span_cols,
        Fintype.card_fin]
      have hle := rank_mul_le_left p.val.1 p.val.2
      rw [p.property, hr] at hle
      exact le_antisymm hle (p.val.1.rank_le_card_width.trans_eq (Fintype.card_fin r))
    have hright : LinearIndependent K p.val.2.row := by
      rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← rank_eq_finrank_span_row,
        Fintype.card_fin]
      have hle := rank_mul_le_right p.val.1 p.val.2
      rw [p.property, hr] at hle
      exact le_antisymm hle (p.val.2.rank_le_card_height.trans_eq (Fintype.card_fin r))
    refine ⟨fun i => (⟨p.val.1.col i, hleft.ne_zero i⟩, ⟨p.val.2.row i, hright.ne_zero i⟩), ?_⟩
    exact (mul_eq_sum_vecMulVec_col_row p.val.1 p.val.2).symm.trans p.property
  left_inv v := by
    apply Subtype.ext
    funext i
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv p := by
    apply Subtype.ext
    exact Prod.ext rfl rfl

/-- Exact number of ordered nonzero vector factorizations of a matrix
as a sum of as many outer products as its rank. -/
theorem natCard_rankOneVectorFactorizations [Fintype K]
    (A : Matrix m n K) (r : ℕ) (hr : A.rank = r) :
    Nat.card {v : Fin r → {u : m → K // u ≠ 0} × {w : n → K // w ≠ 0} //
      ∑ i, vecMulVec (v i).1.val (v i).2.val = A} =
      ∏ i : Fin r, (Fintype.card K ^ r - Fintype.card K ^ i.val) :=
  (Nat.card_congr (rankOneVectorFactorizationsEquiv A r hr)).trans
    (natCard_rankFactorizations A r hr)

end Matrix
