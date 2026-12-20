import ForMathlib.LinearAlgebra.Matrix.RankOneSum

/-!
# Sums of two rank-one matrices

Two outer products with independent left factors and independent right
factors sum to a rank-two matrix. For a fixed rank-one sum, this forces
each summand to share the column or row line of the sum.
-/

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

omit [Fintype m] in
/-- A matrix over a field has rank zero exactly when every entry vanishes. -/
theorem rank_eq_zero_iff_eq_zero (A : Matrix m n K) : A.rank = 0 ↔ A = 0 := by
  classical
  rw [← Matrix.finrank_range_mulVecLin, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  change toLin' A = 0 ↔ A = 0
  rw [← toLin'.map_zero, toLin'.injective.eq_iff]

/-- Every matrix of rank one is an outer product of two nonzero vectors. -/
theorem exists_vecMulVec_eq_of_rank_one {A : Matrix m n K} (hA : A.rank = 1) :
    ∃ (u : m → K) (v : n → K), u ≠ 0 ∧ v ≠ 0 ∧ vecMulVec u v = A := by
  let e : (Fin 1 → K) ≃ₗ[K] A.mulVecLin.range :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      rw [Matrix.finrank_range_mulVecLin, hA])
  let f := (rankOneVectorFactorizationsEquiv A 1 hA).symm
    ((rankFactorizationsEquiv A 1 hA).symm e)
  let u := (f.val 0).1
  let v := (f.val 0).2
  exact ⟨u.val, v.val, u.property, v.property, by simpa only [Fin.sum_univ_one] using f.property⟩

/-- With both factor pairs independent, the sum has rank exactly two. -/
theorem rank_vecMulVec_add_of_independent {u x : m → K} {v y : n → K}
    (hu : LinearIndependent K (![u, x] : Fin 2 → m → K))
    (hv : LinearIndependent K (![v, y] : Fin 2 → n → K)) :
    (vecMulVec u v + vecMulVec x y).rank = 2 := by
  let B : Matrix m (Fin 2) K := of (fun j i => (![u, x] : Fin 2 → m → K) i j)
  let C : Matrix (Fin 2) n K := of ![v, y]
  have hB := LinearIndependent.rank_matrix (M := Bᵀ) hu
  have hC := LinearIndependent.rank_matrix (M := C) hv
  rw [rank_transpose, Fintype.card_fin] at hB
  rw [Fintype.card_fin] at hC
  have hmul : B * C = vecMulVec u v + vecMulVec x y := by
    rw [mul_eq_sum_vecMulVec_col_row, Fin.sum_univ_two]
    rfl
  have hlo := rank_mul_ge B C
  rw [hB, hC, Fintype.card_fin, hmul] at hlo
  have hhi := rank_mul_le_left B C
  rw [hB, hmul] at hhi
  omega

/-- If two matrices of rank one sum to the fixed nonzero outer product,
the first summand shares its column line or its row line. -/
theorem rankOnePair_iff {u : m → K} {v : n → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (B : Matrix m n K) :
    B.rank = 1 ∧ (vecMulVec u v - B).rank = 1 ↔
      B ≠ 0 ∧ B ≠ vecMulVec u v ∧
        (B ∈ Set.range (vecMulVec u) ∨ B ∈ Set.range (fun x => vecMulVec x v)) := by
  classical
  constructor
  · rintro ⟨hB, hC⟩
    have hB0 : B ≠ 0 := by rintro rfl; simp at hB
    have hBA : B ≠ vecMulVec u v := by rintro rfl; simp at hC
    refine ⟨hB0, hBA, ?_⟩
    obtain ⟨x, y, _, _, rfl⟩ := exists_vecMulVec_eq_of_rank_one hB
    by_cases hx : ∃ c : K, c • u = x
    · obtain ⟨c, rfl⟩ := hx
      exact Or.inl ⟨c • y, (vecMulVec_smul _ _ _).trans (smul_vecMulVec _ _ _).symm⟩
    by_cases hy : ∃ c : K, c • v = -y
    · obtain ⟨c, hc⟩ := hy
      have he : (-c) • v = y := by rw [neg_smul, hc, neg_neg]
      refine Or.inr ⟨(-c) • x, ?_⟩
      change vecMulVec ((-c) • x) v = vecMulVec x y
      rw [smul_vecMulVec, ← vecMulVec_smul, he]
    have hi : LinearIndependent K (![x, u] : Fin 2 → m → K) :=
      linearIndependent_fin2.mpr ⟨hu, not_exists.mp hx⟩
    have hj : LinearIndependent K (![-y, v] : Fin 2 → n → K) :=
      linearIndependent_fin2.mpr ⟨hv, not_exists.mp hy⟩
    have ht := rank_vecMulVec_add_of_independent hi hj
    rw [vecMulVec_neg, neg_add_eq_sub, hC] at ht
    omega
  · rintro ⟨hB0, hBA, ⟨y, rfl⟩ | ⟨x, rfl⟩⟩
    · refine ⟨rank_vecMulVec_of_ne_zero hu ?_, ?_⟩
      · rintro rfl
        exact hB0 (by simp)
      · rw [← vecMulVec_sub]
        exact rank_vecMulVec_of_ne_zero hu (fun h => hBA (by rw [sub_eq_zero.mp h]))
    · refine ⟨rank_vecMulVec_of_ne_zero ?_ hv, ?_⟩
      · rintro rfl
        exact hB0 (by simp)
      · rw [← sub_vecMulVec]
        exact rank_vecMulVec_of_ne_zero (fun h => hBA (by rw [sub_eq_zero.mp h])) hv

end Matrix
