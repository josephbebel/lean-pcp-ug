import ForMathlib.LinearAlgebra.Matrix.RankOnePair

/-!
# Linear spaces of matrices of rank at most one

A nonzero such space lies in the space of outer products with a common
left factor or in the space of outer products with a common right factor.
The two families give the sharp dimension bound for rectangular matrices.
-/

namespace Matrix

variable {K m n : Type*} [Field K] [Fintype m] [Fintype n]

/-- The matrices obtained by taking all outer products with a fixed left factor. -/
def fixedLeftFactor (u : m → K) : Submodule K (Matrix m n K) :=
  (vecMulVecBilin K K u).range

/-- The matrices obtained by taking all outer products with a fixed right factor. -/
def fixedRightFactor (v : n → K) : Submodule K (Matrix m n K) :=
  ((vecMulVecBilin K K).flip v).range

omit [Fintype m] [Fintype n] in
/-- Fixing both factor lines leaves exactly the scalar multiples of the
corresponding outer product. -/
theorem fixedLeftFactor_inf_fixedRightFactor (u : m → K) (v : n → K) (hu : u ≠ 0) :
    fixedLeftFactor u ⊓ fixedRightFactor v = K ∙ vecMulVec u v := by
  apply le_antisymm
  · intro B hB
    obtain ⟨hl, hr⟩ := hB
    obtain ⟨w, rfl⟩ := hl
    obtain ⟨x, hx⟩ := hr
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    have hw : (x i / u i) • v = w := by
      funext j
      have h : x i * v j = u i * w j := congrArg (fun A : Matrix m n K => A i j) hx
      change (x i / u i) * v j = w j
      rwa [div_mul_eq_mul_div, div_eq_iff hi, mul_comm (w j)]
    refine Submodule.mem_span_singleton.mpr ⟨x i / u i, ?_⟩
    change (x i / u i) • vecMulVec u v = vecMulVec u w
    rw [← vecMulVec_smul, hw]
  · apply Submodule.span_le.mpr
    intro B hB
    obtain rfl := Set.mem_singleton_iff.mp hB
    exact ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩

/-- A nonzero linear space of matrices of rank at most one has a common
left factor or a common right factor. -/
theorem exists_common_factor_of_forall_rank_le_one
    (S : Submodule K (Matrix m n K)) (hS : S ≠ ⊥) (hrank : ∀ A ∈ S, A.rank ≤ 1) :
    (∃ u : m → K, u ≠ 0 ∧ S ≤ fixedLeftFactor u) ∨
      (∃ v : n → K, v ≠ 0 ∧ S ≤ fixedRightFactor v) := by
  obtain ⟨A, hAS, hA0⟩ := S.ne_bot_iff.mp hS
  have rank_one {B : Matrix m n K} (hBS : B ∈ S) (hB0 : B ≠ 0) : B.rank = 1 := by
    have hpos : B.rank ≠ 0 := fun h => hB0 ((rank_eq_zero_iff_eq_zero B).mp h)
    have hle := hrank B hBS
    omega
  obtain ⟨u, v, hu, hv, rfl⟩ := exists_vecMulVec_eq_of_rank_one (rank_one hAS hA0)
  have hcover {B : Matrix m n K} (hBS : B ∈ S) :
      B ∈ fixedLeftFactor u ∨ B ∈ fixedRightFactor v := by
    by_cases hB0 : B = 0
    · exact Or.inl (hB0.symm ▸ (fixedLeftFactor u).zero_mem)
    by_cases hBA : B = vecMulVec u v
    · exact Or.inl ⟨v, hBA.symm⟩
    have hAB : vecMulVec u v - B ≠ 0 := sub_ne_zero.mpr (Ne.symm hBA)
    exact ((rankOnePair_iff hu hv B).mp
      ⟨rank_one hBS hB0, rank_one (S.sub_mem hAS hBS) hAB⟩).2.2
  by_cases hleft : S ≤ fixedLeftFactor u
  · exact Or.inl ⟨u, hu, hleft⟩
  · change ¬(∀ ⦃B⦄, B ∈ S → B ∈ fixedLeftFactor u) at hleft
    push Not at hleft
    obtain ⟨B, hBS, hBL⟩ := hleft
    have hBR := (hcover hBS).resolve_left hBL
    refine Or.inr ⟨v, hv, ?_⟩
    intro C hCS
    by_contra hCR
    have hCL := (hcover hCS).resolve_right hCR
    rcases hcover (S.add_mem hCS hBS) with hL | hR
    · apply hBL
      simpa only [add_sub_cancel_left] using (fixedLeftFactor u).sub_mem hL hCL
    · apply hCR
      simpa only [add_sub_cancel_right] using (fixedRightFactor v).sub_mem hR hBR

omit [Fintype m] in
/-- Every matrix with a common fixed left factor has rank at most one. -/
theorem rank_le_one_of_mem_fixedLeftFactor {u : m → K} {A : Matrix m n K}
    (hA : A ∈ fixedLeftFactor u) : A.rank ≤ 1 := by
  obtain ⟨v, rfl⟩ := hA
  exact rank_vecMulVec_le u v

omit [Fintype m] in
/-- Every matrix with a common fixed right factor has rank at most one. -/
theorem rank_le_one_of_mem_fixedRightFactor {v : n → K} {A : Matrix m n K}
    (hA : A ∈ fixedRightFactor v) : A.rank ≤ 1 := by
  obtain ⟨u, rfl⟩ := hA
  exact rank_vecMulVec_le u v

omit [Fintype m] in
/-- Fixing a nonzero left factor leaves one free coefficient per column. -/
theorem finrank_fixedLeftFactor {u : m → K} (hu : u ≠ 0) :
    Module.finrank K (fixedLeftFactor (n := n) u) = Fintype.card n := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hinj : Function.Injective (vecMulVecBilin K K u : (n → K) →ₗ[K] Matrix m n K) := by
    intro v v' h
    funext j
    exact mul_left_cancel₀ hi (congrArg (fun A : Matrix m n K => A i j) h)
  rw [fixedLeftFactor, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

omit [Fintype n] in
/-- Fixing a nonzero right factor leaves one free coefficient per row. -/
theorem finrank_fixedRightFactor {v : n → K} (hv : v ≠ 0) :
    Module.finrank K (fixedRightFactor (m := m) v) = Fintype.card m := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  have hinj : Function.Injective ((vecMulVecBilin K K).flip v : (m → K) →ₗ[K] Matrix m n K) := by
    intro u u' h
    funext i
    exact mul_right_cancel₀ hj (congrArg (fun A : Matrix m n K => A i j) h)
  rw [fixedRightFactor, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]

/-- The dimension of a rank-at-most-one matrix space is at most the
larger of its row and column counts. -/
theorem finrank_le_max_of_forall_rank_le_one
    (S : Submodule K (Matrix m n K)) (hrank : ∀ A ∈ S, A.rank ≤ 1) :
    Module.finrank K S ≤ max (Fintype.card m) (Fintype.card n) := by
  by_cases hS : S = ⊥
  · subst S
    rw [finrank_bot]
    exact Nat.zero_le _
  rcases exists_common_factor_of_forall_rank_le_one S hS hrank with ⟨u, hu, h⟩ | ⟨v, hv, h⟩
  · exact (Submodule.finrank_mono h).trans ((finrank_fixedLeftFactor hu).le.trans (le_max_right _ _))
  · exact (Submodule.finrank_mono h).trans ((finrank_fixedRightFactor hv).le.trans (le_max_left _ _))

/-- A nonzero space attaining the dimension bound fills its corresponding
common-factor space, which has the larger dimension. -/
theorem eq_fixedFactor_of_finrank_eq_max
    (S : Submodule K (Matrix m n K)) (hS : S ≠ ⊥) (hrank : ∀ A ∈ S, A.rank ≤ 1)
    (hd : Module.finrank K S = max (Fintype.card m) (Fintype.card n)) :
    (∃ u : m → K, u ≠ 0 ∧ S = fixedLeftFactor u ∧ Fintype.card m ≤ Fintype.card n) ∨
      (∃ v : n → K, v ≠ 0 ∧ S = fixedRightFactor v ∧ Fintype.card n ≤ Fintype.card m) := by
  rcases exists_common_factor_of_forall_rank_le_one S hS hrank with ⟨u, hu, h⟩ | ⟨v, hv, h⟩
  · have hf := finrank_fixedLeftFactor (n := n) hu
    have hle := Submodule.finrank_mono h
    rw [hf, hd] at hle
    have hm := (le_max_left (Fintype.card m) (Fintype.card n)).trans hle
    exact Or.inl ⟨u, hu, Submodule.eq_of_le_of_finrank_eq h (by rw [hd, hf, max_eq_right hm]), hm⟩
  · have hf := finrank_fixedRightFactor (m := m) hv
    have hle := Submodule.finrank_mono h
    rw [hf, hd] at hle
    have hn := (le_max_right (Fintype.card m) (Fintype.card n)).trans hle
    exact Or.inr ⟨v, hv, Submodule.eq_of_le_of_finrank_eq h (by rw [hd, hf, max_eq_left hn]), hn⟩

/-- The dimension bound is attained when both index sets are nonempty. -/
theorem exists_rankAtMostOne_submodule_finrank_eq_max [Nonempty m] [Nonempty n] :
    ∃ S : Submodule K (Matrix m n K), (∀ A ∈ S, A.rank ≤ 1) ∧
      Module.finrank K S = max (Fintype.card m) (Fintype.card n) := by
  classical
  by_cases h : Fintype.card m ≤ Fintype.card n
  · obtain ⟨i⟩ := ‹Nonempty m›
    have hu : (Pi.single i (1 : K) : m → K) ≠ 0 := by
      intro hz
      simpa using congrFun hz i
    exact ⟨fixedLeftFactor (Pi.single i 1), fun _ hA => rank_le_one_of_mem_fixedLeftFactor hA,
      (finrank_fixedLeftFactor hu).trans (max_eq_right h).symm⟩
  · obtain ⟨j⟩ := ‹Nonempty n›
    have hv : (Pi.single j (1 : K) : n → K) ≠ 0 := by
      intro hz
      simpa using congrFun hz j
    exact ⟨fixedRightFactor (Pi.single j 1), fun _ hA => rank_le_one_of_mem_fixedRightFactor hA,
      (finrank_fixedRightFactor hv).trans (max_eq_left (le_of_not_ge h)).symm⟩

end Matrix
